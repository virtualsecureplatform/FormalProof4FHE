module
public import FormalProof4FHE.HasteBoots.HayateRustDeferred
public import FormalProof4FHE.HasteBoots.HayateRustIdentity

@[expose] public section
/-!
# Counting deferred claims in the release verifier

A certificate for each call plan counts the parent claims of the
subtree and positions the lifted verifier and switching handoff.
Loop calls must contribute zero. Every alternative in a mandatory
stage must contribute the same number. All append arguments outside
the announcement routine must have a different label.

The stateful rule below applies these certificates to the actual path.
It can also be applied to a single-opening subtree to locate its
dispatcher at the same offset as its entry.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustOffsets

open HayateRustCalls HayateRustSource HayateRustRun HayateRustFlow HayateRustIdentity
open HayateRustDeferred (claimName)

set_option maxHeartbeats 7000000
set_option maxRecDepth 30000

variable {α S : Type}

def bytes := claimName.toUTF8.data.toList.map fun v => v.toNat % 256

abbrev post := "helper::transcript::impl::append_message"

def outside : List (List Expr) → Bool
  | [.hole :: .bytes value :: _] => value != bytes
  | _ => false

def safeSite (s : Site) : Bool :=
  match s.target with
  | .foreign n => n != post || outside s.operands
  | .body _ => true

def weight (i : Nat) : Nat :=
  if i ≤ prefixed.id || (callDirect.id ≤ i && i ≤ callWired.id) ||
      (callReadyDirect.id ≤ i && i ≤ serveWired.id) then 2
  else if (handoff.id ≤ i && i ≤ keyBatch.id) ||
      (plainEntry.id ≤ i && i ≤ liftEntryTrait.id) || i == beginDeferred.id then 1
  else 0

def place (i : Nat) : Option Nat :=
  if weight i == 2 || i == liftEntryTrait.id then some 0
  else if handoff.id ≤ i && i ≤ keyBatch.id then some 1
  else none

def total : Target → Nat
  | .foreign _ => 0
  | .body i => weight (canon i).val

def origin : Target → Option Nat
  | .foreign _ => none
  | .body i => place (canon i).val

def permits (p : Option Nat) (n : Nat) : Prop := ∀ k, p = some k → n = k

def matchesAt (p : Option Nat) (base : Nat) (s : Site) (n : Nat) : Bool :=
  safeSite s && total s.target == n &&
    match origin s.target with
    | none => true
    | some k => p.map (· + base) == some k

def charge (b : Body) (s : Stage) := total (b.sites (s.must.headD 0)).target

def certified (b : Body) (p : Option Nat) (budget : Nat) : Nat → Plan → Bool
  | n, [] => n == budget
  | n, s :: t =>
    s.loop.all (fun l => matchesAt p n (b.sites l) 0) &&
    s.must.all (fun l => matchesAt p n (b.sites l) (charge b s)) &&
    certified b p budget (n + charge b s) t

def approved (i : Nat) :=
  i == beginDeferred.id || certified (library i) (place i) (weight i) 0 (library i).plan

theorem all_plans (i : Fin HayateRustSource.count) : approved i.val = true := by
  revert i
  decide +kernel

theorem no_other {m : Model α} {a c : Call α} {r : Local α} {s : Site} {l : Nat}
    (h : safeSite s = true) (b : Bound m a r s l c) (eq : s.target = .foreign post) :
    c.arg 1 ≠ Value.bytes bytes := by
  rw [safeSite,eq] at h
  have diff : outside s.operands = true := h
  have args := b.2.2
  generalize s.operands = xs at diff args
  unfold outside at diff
  split at diff
  next x _ =>
    have arg : c.arg 1 = Value.bytes x := args.1
    exact fun e => (bne_iff_ne.mp diff) (Value.bytes.inj (arg.symm.trans e))
  contradiction
variable {pre : Option Nat} {base budget n weight' : Nat} {site : Site}
    {body : Body} {x y : S} {plan : Plan} {ts : List (Line α S)}

theorem matchesAt.ok (h : matchesAt pre n site weight' = true) :
    safeSite site = true ∧ total site.target = weight' ∧
    ∀ start, permits pre start → permits (origin site.target) (start+n) := by
  simp only [matchesAt,Bool.and_eq_true,beq_iff_eq] at h
  refine ⟨h.1.1,h.1.2,?_⟩
  intro start ok k eq
  have test := h.2
  rw [eq] at test
  obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp (beq_iff_eq.mp test)
  rw [ok p hp]

def Tracks (body : Body) (pos : S → Nat) (e : Line α S) :=
  safeSite (body.sites e.letter) = true →
    pos e.data.stop = pos e.data.start + total (body.sites e.letter).target

def ChildAt (body : Body) (pos : S → Nat) (pre : Option Nat) (base budget : Nat)
    (e : Line α S) :=
  base ≤ pos e.data.start ∧
  pos e.data.start + total (body.sites e.letter).target ≤ base + budget ∧
  (permits pre base → permits (origin (body.sites e.letter).target) (pos e.data.start))

theorem measured (pos : S → Nat)
    (ctrl : Follows plan ts)
    (across : Across x ts y)
    (calls : ∀ e ∈ ts, Tracks body pos e)
    (begin : pos x = base+n)
    (check : certified body pre budget n plan = true) :
    pos y = base + budget ∧ pos x ≤ pos y ∧
      ∀ e ∈ ts, ChildAt body pos pre base budget e := by
  induction ctrl generalizing x n with
  | nil =>
    cases across
    have h : n = budget := beq_iff_eq.mp check
    exact ⟨by rwa [h] at begin,Nat.le_refl _,by simp⟩
  | @repeatCall s rest l tail e here _ ih =>
    cases across with
    | @cons x z y es _ _ _ ac =>
      have valid := check
      simp only [certified,Bool.and_eq_true] at valid
      obtain ⟨safe,delta,place⟩ := matchesAt.ok (List.all_eq_true.mp valid.1.1 l here)
      have eq : pos z = pos x := (calls _ List.mem_cons_self safe).trans (by rw [delta,Nat.add_zero])
      obtain ⟨a,le,all⟩ := ih ac (fun e he => calls e (List.mem_cons_of_mem _ he))
        (eq.trans begin) check
      refine ⟨a,by omega,?_⟩
      intro e mem
      rcases List.mem_cons.mp mem with rfl|hlt
      · change base ≤ pos x ∧ pos x + total (body.sites l).target ≤ _ ∧
          (permits pre base → permits (origin (body.sites l).target) (pos x))
        rw [begin,delta]
        exact ⟨by omega,by omega,place base⟩
      exact all e hlt
  | @advance s rest l tail e here _ ih =>
    cases across with
    | @cons x z y es _ _ _ ac =>
      simp only [certified,Bool.and_eq_true] at check
      obtain ⟨safe,delta,place⟩ := matchesAt.ok (List.all_eq_true.mp check.1.2 l here)
      have eq : pos z = pos x + charge body s :=
        (calls _ List.mem_cons_self safe).trans (congrArg _ delta)
      obtain ⟨a,le,all⟩ := ih ac (fun e he => calls e (List.mem_cons_of_mem _ he))
        (by rw [eq,begin,Nat.add_assoc]) check.2
      refine ⟨a,by omega,?_⟩
      intro e mem
      rcases List.mem_cons.mp mem with rfl|hlt
      · change base ≤ pos x ∧ pos x + total (body.sites l).target ≤ _ ∧
          (permits pre base → permits (origin (body.sites l).target) (pos x))
        rw [begin,delta]
        exact ⟨by omega,by omega,place base⟩
      exact all e hlt
variable {m : Model α} {fx : Effects α S} {fn : Target} {c : Call α}
    {i : Nat} {r : Local α} {idx : S → Nat} {pick : Option Nat}

/-- On the full execution use the prescribed offset. On a subtree
    with at most one opening, use the actual offset at its entry. -/
def Allowed (pick : Option Nat) (fn : Target) (atPos : Nat) :=
  match pick with
  | none => permits (origin fn) atPos
  | some j => total fn ≤ 1 ∧ (total fn = 1 → atPos = j)

theorem child_allowed {e : Line α S}
    (ok : Allowed pick fn base) (h : ChildAt body idx (origin fn) base (total fn) e) :
    Allowed pick (body.sites e.letter).target (idx e.data.start) := by
  cases pick with
  | none => exact h.2.2 ok
  | some j =>
    obtain ⟨a,b⟩ := ok
    obtain ⟨left,right,_⟩ := h
    refine ⟨by omega,?_⟩
    intro he
    have := b (by omega)
    omega

theorem announcement (l : Nat) (n : Nat) (choice : Option Nat) :
    Allowed choice (beginDeferred.method.sites l).target n := by
  have eq : total (beginDeferred.method.sites l).target = 0 ∧
      origin (beginDeferred.method.sites l).target = none := by
    match l with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _+8 => exact ⟨rfl,rfl⟩
  cases choice <;> simp [Allowed,eq.1,eq.2,permits]

theorem frame_count
    (ctrl : Follows (library i).plan ts)
    (across : Across x ts y)
    (calls : ∀ e ∈ ts, Tracks (library i) idx e)
    (special : library i = beginDeferred.method → idx y = idx x + 1) :
    idx y = idx x + total (.body i) ∧
    ∀ choice, Allowed choice (.body i) (idx x) →
      ∀ e ∈ ts, Allowed choice ((library i).sites e.letter).target (idx e.data.start) := by
  rcases Bool.or_eq_true_iff.mp (all_plans (canon i)) with hm|other
  · have he : (canon i).val = beginDeferred.id := beq_iff_eq.mp hm
    have name : library i = beginDeferred.method := (indexed i).trans (by rw [he];rfl)
    refine ⟨by rw [total,he];exact special name,?_⟩
    intro choice _ e _
    rw [name]
    exact announcement _ _ _
  rw [← indexed] at other
  obtain ⟨delta,_,within⟩ := measured idx ctrl across calls (base := idx x)
    (by rw [Nat.add_zero]) other
  exact ⟨delta,fun _ h e he => child_allowed h (within e he)⟩
variable {R : S → S → Prop} {first last : S} {next : Model α}

theorem reindex {j : Nat} (eq : library i = library j)
    (h : Run library m fx (.body i) c x y) : Run library m fx (.body j) c x y := by
  cases h with
  | frame r ts result state ctrl seq args sub =>
    rw [eq] at result state ctrl args sub
    exact .frame r ts result state ctrl seq args sub

theorem annotate
    (names : m.named = next.named)
    (refl : ∀ s, R s s) (trans : ∀ {s t u}, R s t → R t u → R s u)
    (leaf : ∀ {name a s t}, m.primitive name a → fx.leaf name a s t → R s t)
    (outside : ∀ {name a s t}, Run library m fx (.foreign name) a s t →
      fx.leaf name a s t → R first s → R t last →
      (name = post → a.arg 1 ≠ Value.bytes bytes) → idx t = idx s)
    (special : ∀ {a s t}, Run library m fx (.body beginDeferred.id) a s t →
      R first s → R t last → idx t = idx s + 1)
    (marker : ∀ {target a s t}, Run library m fx target a s t →
      R first s → R t last → Allowed pick target (idx s) →
      next.primitive (target.method library) a)
    (run : Run library m fx fn c x y) (before : R first x) (after : R y last) :
    ((fn = .foreign post → c.arg 1 ≠ Value.bytes bytes) → idx y = idx x + total fn) ∧
      (Allowed pick fn (idx x) → Returns library next fn c) := by
  induction run with
  | foreign base call =>
    exact ⟨fun h => outside (.foreign base call) call before after
      (fun eq => h (congrArg _ eq)),fun ok => .primitive
        (marker (.foreign base call) before after ok)⟩
  | @frame i a s u r es res state path seq args sub ih =>
    have ctrl := (library i).certified (accepts_widen
      (fun _ h => (List.mem_filter.mp h).1) path)
    have parts : ∀ e ∈ es, R e.data.start e.data.stop := fun e h =>
      (sub e h (ctrl.passed e h)).fold refl trans leaf
    have invoked := fun e he =>
      let seg := seq.split refl trans parts e he
      ih e he (ctrl.passed e he) (trans before seg.1) (trans seg.2 after)
    have parent : Run library m fx (.body i) a s u :=
      .frame r es res state path seq args sub
    have checked : ∀ e ∈ es, Tracks (library i) idx e := by
      intro e he test
      exact (invoked e he).1 (no_other test (args e he (ctrl.passed e he)))
    obtain ⟨delta,offset⟩ := frame_count ctrl seq checked (fun eq =>
      special (reindex (j := beginDeferred.id) eq parent) before after)
    refine ⟨fun _ => delta,?_⟩
    intro ok
    refine .frame r (es.map forget) (marker parent before after ok) ?_ ?_ ?_
    · rw [← active_eq names]
      obtain ⟨k,h⟩ := path
      exact ⟨k,erase h⟩
    · intro l c mem
      obtain ⟨⟨k,b,w⟩,hw,eq⟩ := List.mem_map.mp mem
      cases eq
      rw [← bound_eq names]
      exact args _ hw rfl
    intro l c mem
    obtain ⟨⟨k,b,w⟩,hw,eq⟩ := List.mem_map.mp mem
    cases eq
    exact (invoked _ hw).2 (offset pick ok _ hw)
end FormalProof4FHE.HasteBoots.HayateRustOffsets
