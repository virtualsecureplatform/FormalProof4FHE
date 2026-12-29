module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcFrame

@[expose] public section
/-!
# Restrict external changes to allocations and argument references
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcEffects

open HayateRustUllbc HayateRustUllbcHeap
open HayateRustUllbcStore (store replace)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {mem out before : Heap} {v : Datum} {addr : Address} {r : Root} {args : List Datum}
/-- External calls can follow references passed in arguments, including
    references inside aggregates. They receive no instruction for writing a
    caller's local by slot number. -/
inductive Path
  | arg (index : Nat)
  | field (base : Path) (form : Field) (index : Nat)
  | element (base : Path) (index : Nat)
  | deref (base : Path)

def follow (mem : Heap) (xs : List Datum) : Path → Option Datum
  | .arg k => do (← xs[k]?).present
  | .field p form k => do
    let fields ← (← follow mem xs p).fields form
    (← fields[k]?).present
  | .element p k => do
    let items ← (← follow mem xs p).elements
    (← items[k]?).present
  | .deref p => do (← (← follow mem xs p).target).load mem

inductive Change
  | allocate (id : Nat) (value : Datum)
  | update (path : Path) (value : Datum)

/-- Resolve every update against the original arguments and memory.
    A write earlier in the list cannot supply a new target for the
    next update. An allocation requires a vacant cell. -/
def destination (before : Heap) (args : List Datum) : Change → Option Address
  | .allocate id _ => some (.root (.allocation id))
  | .update p _ => (follow before args p).bind Datum.target

def apply (before : Heap) (args : List Datum) (mem : Heap) (change : Change) : Option Heap := do
  let addr ← destination before args change
  match change with
  | .allocate id v =>
    match mem (.allocation id) with
    | .vacant => store mem addr v
    | _ => none
  | .update _ v => store mem addr v

def effects (mem : Heap) (args : List Datum) (changes : List Change) :=
  changes.foldlM (apply mem args) mem

def base : Address → Option Root
  | .root r => some r
  | .staticText _ => none
  | .field a .. | .element a _ | .metadata a | .slice a _ => base a
theorem store_away (ok : store mem addr v = some out)
    (other : base addr ≠ some r ∨ ∃ i, r = .global i) :
    out r = mem r := by
  induction addr generalizing v with
  | root src =>
    cases src <;> simp only [store,Option.some.injEq] at ok <;> try contradiction
    all_goals
      cases ok
      apply HayateRustUllbcStore.away
      rintro rfl
      rcases other with h | ⟨i,h⟩ <;> first | exact h rfl | contradiction
  | field a form k ih =>
    rw [store] at ok
    obtain ⟨x,_,run⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨ys,_,step⟩ := Option.bind_eq_some_iff.mp run
    split at step
    · exact ih step other
    · contradiction
  | element a k ih =>
    rw [store] at ok
    obtain ⟨x,_,run⟩ := Option.bind_eq_some_iff.mp ok
    cases x <;> try contradiction
    all_goals
      simp only at run
      split at run
      · exact ih run other
      · contradiction
  | slice a n ih =>
    cases v <;> try contradiction
    rw [store] at ok
    obtain ⟨obj,_,step⟩ := Option.bind_eq_some_iff.mp ok
    cases obj <;> try contradiction
    all_goals
      simp only at step
      split at step <;> first | contradiction | exact ih step other
  | staticText | metadata => contradiction
theorem applied {change : Change} (ok : apply before args mem change = some out) :
    ∃ addr value, destination before args change = some addr ∧ store mem addr value = some out := by
  rw [apply] at ok
  obtain ⟨ptr,hit,run⟩ := Option.bind_eq_some_iff.mp ok
  cases change with
  | update p v => exact ⟨ptr,v,hit,run⟩
  | allocate id v =>
    simp only at run
    split at run <;> first | contradiction | exact ⟨ptr,v,hit,run⟩

variable {changes : List Change}

theorem preserved (ok : changes.foldlM (apply before args) mem = some out)
    (away : ∀ c ∈ changes, ∀ a, destination before args c = some a →
      base a ≠ some r ∨ ∃ i, r = .global i) : out r = mem r := by
  induction changes generalizing mem with
  | nil => cases ok; rfl
  | cons c cs ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨mid,start,tail⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨a,v,hit,wrote⟩ := applied start
    have later := ih tail (fun c h => away c (List.mem_cons_of_mem _ h))
    exact later.trans (store_away wrote (away _ List.mem_cons_self a hit))

theorem global (ok : effects mem args changes = some out) (i : Nat) :
    out (.global i) = mem (.global i) :=
  preserved ok (fun _ _ _ _ => .inr ⟨i,rfl⟩)
theorem local_unchanged {d : Nat} (ok : effects mem args changes = some out)
    (away : ∀ p a, (follow mem args p).bind Datum.target = some a →
      base a ≠ some (.localSlot d)) :
    out (.localSlot d) = mem (.localSlot d) := by
  apply preserved ok
  intro c _ a hit
  left
  cases c with
  | allocate id v => cases hit; intro h; cases h
  | update path v => exact away path a hit
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcEffects
