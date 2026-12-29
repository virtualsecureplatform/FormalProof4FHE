module
public import Std

@[expose] public section
/-!
# Normal return paths in the Rust verifier

The control projection retains the zero discriminant bit of selected
locals. In particular `Ok`, `Continue` and boolean `false` have bit
`true`. Unobserved computations have unrestricted outcomes. A result
check emits an event *at the call*, before its result is inspected.

An invariant is checked independently for every edge, including loop
back edges. It constrains executions that can still reach an accepting
return. An incorrect certificate for an unreachable branch cannot
remove that branch from the execution relation.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustFlow

abbrev Store := Nat → Bool

inductive Action
  | skip
  | guard (slot : Nat) (zero : Bool)
  | set (slot : Nat) (zero : Bool)
  | copy (dst src : Nat)
  | unknown (dst : Nat)
  | call (letter dst : Nat)
  | predicate (letter dst : Nat)
  | visit (letter : Nat)
  deriving DecidableEq, Repr

structure Edge where
  src : Nat
  act : Action
  dst : Nat
  deriving DecidableEq, Repr

abbrev Graph := List Edge

structure Event (α : Type) where
  letter : Nat
  passed : Bool
  data : α
  deriving Repr

variable {α : Type}

def update (s : Store) (dst : Nat) (b : Bool) : Store :=
  fun i => if i = dst then b else s i

def enabled : Action → Store → Prop
  | .guard i b, s => s i = b
  | _, _ => True

def effect (s : Store) (choice : Bool) : Action → Store
  | .set i b => update s i b
  | .copy i j => update s i (s j)
  | .unknown i | .call _ i => update s i choice
  | .predicate _ i => update s i (!choice)
  | _ => s

def emit (choice : Bool) (data : α) : Action → List (Event α)
  | .call l _ | .predicate l _ => [⟨l,choice,data⟩]
  | .visit l => [⟨l,true,data⟩]
  | _ => []

/-- Node 1 is the entry. The last edge into node 0 tests the
return discriminant. No path length or loop bound is assumed. -/
inductive Path (g : Graph) : Nat → Store → List (Event α) → Prop
  | halt (s) : Path g 0 s []
  | step {e : Edge} {s : Store} {t : List (Event α)} (choice : Bool) (x : α)
      (member : e ∈ g) (ok : enabled e.act s)
      (rest : Path g e.dst (effect s choice e.act) t) :
      Path g e.src s (emit choice x e.act ++ t)

def Accepts (g : Graph) (t : List (Event α)) := ∃ s, Path g 1 s t

/-- Before the next mandatory call, a loop may execute any number
of the indicated checks. Each observed check must pass. -/
structure Stage where
  loop : List Nat
  must : List Nat
  deriving DecidableEq, Repr

abbrev Plan := List Stage

inductive Follows : Plan → List (Event α) → Prop
  | nil : Follows [] []
  | repeatCall {p : Stage} {ps : Plan} {l t} (x : α)
      (here : l ∈ p.loop) (tail : Follows (p :: ps) t) :
      Follows (p :: ps) (⟨l,true,x⟩ :: t)
  | advance {p : Stage} {ps : Plan} {l t} (x : α)
      (here : l ∈ p.must) (tail : Follows ps t) :
      Follows (p :: ps) (⟨l,true,x⟩ :: t)

theorem Follows.passed {plan : Plan} {t : List (Event α)}
    (matchPlan : Follows plan t) : ∀ e ∈ t, e.passed = true := by
  induction matchPlan with
  | nil => simp
  | repeatCall _ _ _ ih | advance _ _ _ ih =>
    intro e h
    rcases List.mem_cons.mp h with rfl | h
    · rfl
    · exact ih e h

theorem Follows.first {p : Stage} {ps : Plan} {t : List (Event α)}
    (h : Follows (p :: ps) t) :
    ∃ before l x after, t = before ++ ⟨l,true,x⟩ :: after ∧
      (∀ e ∈ before, e.letter ∈ p.loop ∧ e.passed = true) ∧ l ∈ p.must ∧ Follows ps after := by
  induction t with
  | nil => cases h
  | cons e t ih =>
    cases h with
    | @repeatCall _ _ k _ y here tail =>
      obtain ⟨b,l,x,a,rfl,hb,hl,ha⟩ := ih tail
      refine ⟨⟨k,true,y⟩ :: b,l,x,a,rfl,?_,hl,ha⟩
      intro e h
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨here,rfl⟩
      exact hb _ h
    | @advance _ _ k _ y here tail => exact ⟨[],k,y,_,rfl,by simp,here,tail⟩

inductive Need
  | never
  | any
  | bit (slot : Nat) (zero : Bool)
  deriving DecidableEq, Repr

def Need.holds (s : Store) : Need → Prop
  | .never => False
  | .any => True
  | .bit i b => s i = b

def Need.weaker (p q : Need) : Bool :=
  p == .never || q == .any || p == q

theorem Need.implies {p q : Need} {s : Store} (h : p.weaker q) (hp : p.holds s) :
    q.holds s := by
  simp only [weaker, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (rfl|rfl)|rfl
  · contradiction
  · trivial
  exact hp

def Need.expect (a b : Bool) : Need := if a = b then .any else .never

def Need.written (i : Nat) (b : Bool) : Need → Need
  | .bit j c => if j = i then expect b c else .bit j c
  | q => q

def Need.copied (i j : Nat) : Need → Need
  | .bit k c => .bit (if k = i then j else k) c
  | q => q

/-- With two distinct requirements, retaining either one is sound. -/
def Need.restrict (i : Nat) (b : Bool) : Need → Need
  | .never => .never
  | .any => .bit i b
  | .bit j c => if j = i ∧ b ≠ c then .never else .bit j c

def back (choice : Bool) (q : Need) : Action → Need
  | .guard i b => q.restrict i b
  | .set i b => q.written i b
  | .copy i j => q.copied i j
  | .unknown i | .call _ i => q.written i choice
  | .predicate _ i => q.written i (!choice)
  | _ => q

private theorem written {i b s q} (h : Need.holds (update s i b) q) :
    Need.holds s (q.written i b) := by
  cases q with
  | bit j c =>
    simp only [Need.holds,update] at h
    by_cases e : j = i
    · simp only [e,ite_true] at h
      simp [Need.written,Need.expect,e,h,Need.holds]
    · simpa [Need.written,Need.holds,e] using h
  | _ => exact h

theorem backward {a : Action} {s q b} (ok : enabled a s)
    (h : Need.holds (effect s b a) q) : Need.holds s (back b q a) := by
  cases a with
  | skip | visit => exact h
  | set | unknown | call | predicate => exact written h
  | copy i j =>
    cases q with
    | bit k c => by_cases e : k = i <;>
        simpa [Need.holds,back,Need.copied,e,effect,update] using h
    | _ => exact h
  | guard i z =>
    cases q with
    | never => exact h
    | any => exact ok
    | bit j c =>
      change s i = z at ok
      change s j = c at h
      have ne : ¬ (j = i ∧ z ≠ c) := fun ⟨e,n⟩ => n (ok.symm.trans (e ▸ h))
      simpa [Need.holds,back,Need.restrict,ne] using h

structure Note where
  need : Need
  pos : Nat
  deriving Repr

def progress (p q : Plan) (l : Nat) : Bool :=
  match p with
  | [] => false
  | i :: rest => (i.loop.contains l && q == p) || (i.must.contains l && q == rest)

def allowed (p q : Plan) (choice : Bool) : Action → Bool
  | .call l _ | .predicate l _ => choice && progress p q l
  | .visit l => progress p q l
  | _ => q == p

private theorem takeCall {p q : Plan} {l : Nat} {t : List (Event α)}
    (x : α) (step : progress p q l) (rest : Follows q t) :
    Follows p (⟨l,true,x⟩ :: t) := by
  cases p with
  | nil => contradiction
  | cons i ps =>
    simp only [progress,Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem,
      beq_iff_eq] at step
    rcases step with ⟨h,rfl⟩ | ⟨h,rfl⟩
    · exact .repeatCall x h rest
    · exact .advance x h rest

theorem prepend {p q : Plan} {a : Action} {choice : Bool} {t : List (Event α)}
    (x : α) (h : allowed p q choice a) (rest : Follows q t) :
    Follows p (emit choice x a ++ t) := by
  cases a with
  | call l i | predicate l i =>
    obtain ⟨rfl,h⟩ := Bool.and_eq_true_iff.mp h
    exact takeCall x h rest
  | visit l => exact takeCall x h rest
  | _ => simp only [allowed,beq_iff_eq] at h; subst q; exact rest

abbrev Table := Nat → Note

/-- Compact certificate representation. The certificate is untrusted.
Only the result of checking every edge is used in the theorem. -/
def unpack (words : Nat) : Table := fun i =>
  let word := (words >>> (32*i)) % 4294967296
  let tag := word / 256
  let cond := if tag = 0 then Need.never else if tag = 1 then Need.any
    else Need.bit (tag / 2 - 1) (tag % 2 == 1)
  ⟨cond,word % 256⟩

def edge (plan : Plan) (mark : Table) (e : Edge) (b : Bool) : Bool :=
  let p := mark e.src
  let q := mark e.dst
  let u := back b q.need e.act
  u == .never || (u.weaker p.need && allowed (plan.drop p.pos) (plan.drop q.pos) b e.act)

def check (g : Graph) (plan : Plan) (mark : Table) : Bool :=
  (mark 1).pos == 0 && (mark 0).need == .any && (mark 0).pos == plan.length &&
    g.all (fun e => edge plan mark e true && edge plan mark e false)

theorem sound {g : Graph} {plan : Plan} {mark : Table}
    (ok : check g plan mark) {pc : Nat} {s} {t : List (Event α)} (path : Path g pc s t) :
    (mark pc).need.holds s ∧ Follows (plan.drop (mark pc).pos) t := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at ok
  induction path with
  | halt s =>
    rw [ok.1.1.2,ok.1.2,List.drop_length]
    exact ⟨trivial,.nil⟩
  | @step e s t b x mem yes _ ih =>
    have ht : edge plan mark e b := by
      cases b
      · exact (ok.2 e mem).2
      · exact (ok.2 e mem).1
    have h := backward yes ih.1
    simp only [edge,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ht
    rcases ht with bad | ⟨le,label⟩
    · rw [bad] at h
      contradiction
    exact ⟨Need.implies le h,prepend x label ih.2⟩

theorem passed {g : Graph} {plan : Plan} {mark : Table} {t : List (Event α)}
    (ok : check g plan mark) (h : Accepts g t) : ∀ e ∈ t, e.passed = true := by
  obtain ⟨s,path⟩ := h
  exact (sound ok path).2.passed

theorem accepted {g : Graph} {plan : Plan} {mark : Table} {t : List (Event α)}
    (ok : check g plan mark) (h : Accepts g t) : Follows plan t := by
  obtain ⟨s,path⟩ := h
  have finish := (sound ok path).2
  have start := ((Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp ok).1).1).1)
  rw [beq_iff_eq.mp start,List.drop_zero] at finish
  exact finish

end FormalProof4FHE.HasteBoots.HayateRustFlow
