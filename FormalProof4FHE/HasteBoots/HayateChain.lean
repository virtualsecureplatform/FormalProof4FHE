module
public import FormalProof4FHE.HasteBoots.HayateDatabase
public import Mathlib.Data.Set.Finite.List

@[expose] public section
/-!
# Extracting an addressed authentication path

A parser starts with a digest and a public state. Each preimage either
completes the path with a message or determines the next digest and
state. A path certificate records the queries and answers in root to
leaf order. The nonadaptive verifier can recheck all of them at once.
-/
namespace FormalProof4FHE.HasteBoots.HayateChain

open InputIndexedOracle (Input)
open NativeRootMessage (Digest)
open WhirMultiProof (Cache Collision Adds)
open WhirCacheAgreement (Extends)
open HayateDatabase (Probe)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000

abbrev Entries (X : Type) := List (X × Digest)

structure Path (X : Type) (k : ℕ) where
  list : Entries X
  limit : list.length ≤ k

variable {X S M : Type} {k : ℕ}

@[ext] theorem Path.ext (a b : Path X k) (h : a.list = b.list) : a = b := by
  cases a
  cases b
  congr

instance [Finite X] : Fintype (Path X k) :=
  letI : Fintype {l : Entries X // l.length ≤ k} := (List.finite_length_le (X × Digest) k).fintype
  Fintype.ofEquiv {l : Entries X // l.length ≤ k} (Equiv.mk (β := Path X k)
    (fun l => ⟨l.val,l.property⟩) (fun p => ⟨p.list,p.limit⟩)
    (fun _ => rfl) (fun _ => rfl))

def cons (x : X) (d : Digest) (p : M × Path X k) : M × Path X (k+1) :=
  (p.1,⟨(x,d)::p.2.list,Nat.succ_le_succ p.2.limit⟩)

abbrev Parser (S X M : Type) := S → X → Option (M ⊕ (Digest × S))

variable (enc : X ↪ Input) (parse : Parser S X M) (old : Cache)

/-- This is a syntax check. It makes no oracle calls. -/
inductive Follows : S → Digest → M → Entries X → Prop
  | leaf {s x m} (d : Digest) (seen : parse s x = some (.inl m)) : Follows s d m [(x,d)]
  | node {s x m e t l} (d : Digest) (seen : parse s x = some (.inr (e,t)))
      (tail : Follows t e m l) : Follows s d m ((x,d)::l)

def present (l : Entries X) := ∀ z ∈ l, old (enc z.1) = some z.2

def get (d : Digest) : Option X :=
  if h : ∃ x, old (enc x) = some d then some h.choose else none

theorem stored {d : Digest} {x : X} (h : get enc old d = some x) : old (enc x) = some d := by
  unfold get at h
  split at h
  · next hex =>
      rw [← Option.some.inj h]
      exact hex.choose_spec
  contradiction

theorem found (free : ¬ Collision old) {x : X} {d : Digest}
    (h : old (enc x) = some d) : get enc old d = some x := by
  have yes : ∃ y, old (enc y) = some d := ⟨x,h⟩
  rw [get,dite_eq_left yes]
  apply congrArg some
  apply enc.injective
  exact by_contra fun ne => free ⟨_,_,_,ne,yes.choose_spec,h⟩

def read : (k : ℕ) → S → Digest → Option (M × Path X k)
  | 0, _, _ => none
  | k+1, s, d =>
    match get enc old d with
    | none => none
    | some x =>
      match parse s x with
      | none => none
      | some (.inl m) => some (m,⟨[(x,d)],by simp⟩)
      | some (.inr (e,t)) => (read k t e).map (cons x d)

theorem sound {s : S} {d : Digest} {z : M × Path X k} (h : read enc parse old k s d = some z) :
    Follows parse s d z.1 z.2.list ∧ present enc old z.2.list := by
  induction k generalizing s d with
  | zero => simp [read] at h
  | succ k ih =>
    rw [read] at h
    split at h
    · contradiction
    next x hx =>
      have cell := stored enc old hx
      split at h
      · contradiction
      · next m leaf =>
          obtain rfl := (Option.some.inj h).symm
          exact ⟨.leaf d leaf,by simpa [present] using cell⟩
      next e t node =>
        obtain ⟨p,hp,hz⟩ := Option.map_eq_some_iff.mp h
        subst z
        obtain ⟨shape,ok⟩ := ih hp
        refine ⟨.node d node shape,?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl|inside
        · exact cell
        exact ok a inside

theorem complete (free : ¬ Collision old) {s : S} {d : Digest} {m : M} {l : Entries X}
    (shape : Follows parse s d m l) (ok : present enc old l) (bound : l.length ≤ k) :
    read enc parse old k s d = some (m,⟨l,bound⟩) := by
  induction shape generalizing k with
  | @leaf s x m d leaf =>
    cases k with
    | zero => simp at bound
    | succ k =>
      have h := found enc old free (x := x) (d := d) (ok _ List.mem_cons_self)
      simp only [read,h,leaf]
  | @node s x m e t l d node _ ih =>
    cases k with
    | zero => simp at bound
    | succ k =>
      have h := found enc old free (x := x) (d := d) (ok _ List.mem_cons_self)
      have tail := ih (k := k) (fun a ha => ok a (List.mem_cons_of_mem _ ha))
        (Nat.le_of_succ_le_succ bound)
      simp only [read,h,node,tail,Option.map_some,cons]

def next (s : S) (d : Digest) : Option (Digest × S) := do
  let x ← get enc old d
  match ← parse s x with
  | .inl _ => none
  | .inr p => some p

def watch : ℕ → S → Digest → Finset Digest
  | 0, _, _ => ∅
  | k+1, s, d => insert d (match next enc parse old s d with
    | none => ∅
    | some (e,t) => watch k t e)

theorem bound (k : ℕ) (s : S) (d : Digest) : (watch enc parse old k s d).card ≤ k := by
  induction k generalizing s d with
  | zero => simp [watch]
  | succ k ih =>
    rw [watch]
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    split
    · simp
    exact ih _ _

theorem get_same {final : Cache} {t : Finset Digest} {d : Digest} (le : Extends old final)
    (safe : ¬ Adds old final t) (mem : d ∈ t) : get enc old d = get enc final d := by
  have eq : (fun x => old (enc x) = some d) = (fun x => final (enc x) = some d) := by
    funext x
    exact propext ⟨le _ _,fun h => by_contra fun no => safe ⟨_,_,mem,h,no⟩⟩
  let choose := fun p : X → Prop => if h : ∃ x, p x then some h.choose else none
  exact congrArg choose eq

theorem stable {final : Cache} (le : Extends old final) (k : ℕ) (s : S) (d : Digest)
    (safe : ¬ Adds old final (watch enc parse old k s d)) :
    read enc parse old k s d = read enc parse final k s d := by
  induction k generalizing s d with
  | zero => rfl
  | succ k ih =>
    rw [watch] at safe
    have eq := get_same enc old le safe (Finset.mem_insert_self ..)
    rw [read,read,← eq]
    cases hx : get enc old d with
    | none => rfl
    | some x =>
      dsimp only
      cases hr : parse s x with
      | none => rfl
      | some r =>
        cases r with
        | inl m => rfl
        | inr z =>
          obtain ⟨e,t⟩ := z
          have h : next enc parse old s d = some (e,t) := by simp [next,hx,hr]
          rw [h] at safe
          exact congrArg (Option.map (cons x d)) (ih t e (by
            rintro ⟨a,y,mem,hf,ho⟩
            exact safe ⟨_,_,Finset.mem_insert_of_mem mem,hf,ho⟩))

def probe (k : ℕ) (s : S) (d : Digest) : Probe (Option (M × Path X k)) k where
  read old := read enc parse old k s d
  watch old := watch enc parse old k s d
  bound old := bound enc parse old k s d
  stable old _ le _ := stable enc parse old le k s d

end
end FormalProof4FHE.HasteBoots.HayateChain
