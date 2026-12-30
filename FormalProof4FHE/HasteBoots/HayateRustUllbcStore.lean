module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcHeap

@[expose] public section
/-!
# Update fields and array elements through resolved addresses
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcStore

open HayateRustUllbc HayateRustUllbcHeap
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {mem after : Heap} {ptr : Address} {v : Datum} {r : Root} {n : Nat}
def replace (mem : Heap) (r : Root) (v : Datum) : Heap :=
  fun q => if q = r then v else mem q

def rebuild : Field → List Datum → Datum
  | .tuple _, xs => .tuple xs
  | .adt id variant, xs => .data id variant xs

/-- A write to an unsized view replaces exactly its visible prefix.
    Rust cannot resize the allocation through a slice. The underlying
    array or vector kind, suffix and pointer metadata are preserved. -/
def store (mem : Heap) : Address → Datum → Option Heap
  | .root (.global _), _ => none
  | .root base, x => some (replace mem base x)
  | .field base form k, x => do
    let obj ← base.load mem
    let fields ← obj.fields form
    if k < fields.length then store mem base (rebuild form (fields.set k x)) else none
  | .element base k, x => do
    match ← base.load mem with
    | .array xs =>
      if k < xs.length then store mem base (.array (xs.set k x)) else none
    | .vector xs =>
      if k < xs.length then store mem base (.vector (xs.set k x)) else none
    | _ => none
  | .slice base n, .array ys => do
    match ← base.load mem with
    | .array xs =>
      if ys.length = n ∧ n ≤ xs.length then store mem base (.array (ys ++ xs.drop n)) else none
    | .vector xs =>
      if ys.length = n ∧ n ≤ xs.length then store mem base (.vector (ys ++ xs.drop n)) else none
    | _ => none
  | .staticText _, _ | .metadata _, _ | .slice .., _ => none

def write (mem : Heap) (p : Place) (v : Datum) : Option Heap := do
  let q ← address mem p
  store mem q v

theorem root_eq (mem : Heap) (r : Root) (v : Datum) : replace mem r v r = v := by
  simp [replace]

theorem away {s : Root} (h : s ≠ r) : replace mem r v s = mem s := by
  simp [replace,h]

theorem data_fields {x : Datum} {form : Field} {xs : List Datum}
    (ok : x.fields form = some xs) (n : Nat) (y : Datum) :
    (rebuild form (xs.set n y)).fields form = some (xs.set n y) := by
  cases form with
  | adt => simp [rebuild, Datum.fields]
  | tuple arity =>
    cases x <;> try contradiction
    simp only [Datum.fields] at ok
    split at ok
    · cases ok
      simp_all only [rebuild,Datum.fields,List.length_set,ite_true]
    · contradiction

theorem present_rebuild (form : Field) (xs : List Datum) :
    (rebuild form xs).present = some (rebuild form xs) := by cases form <;> rfl
/-- A successful update is visible through every alias of the same
    resolved address. Moving a value out leaves a vacant place. -/
theorem load_store (ok : store mem ptr v = some after) :
    ptr.load after = v.present := by
  induction ptr generalizing v with
  | root base =>
    cases base <;> simp only [store,Option.some.injEq] at ok <;> try contradiction
    all_goals cases ok; simp only [Address.load,root_eq]
  | field base form k ih =>
    rw [store] at ok
    obtain ⟨x,readBase,step⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨xs,valid,next⟩ := Option.bind_eq_some_iff.mp step
    split at next
    · rename_i lt
      rw [Address.load,ih next,present_rebuild]
      change ((rebuild form (xs.set k v)).fields form).bind
        (fun ys => ys[k]?.bind Datum.present) = v.present
      rw [data_fields valid,Option.bind_some,List.getElem?_set_self lt]
      rfl
    · contradiction
  | element base k ih =>
    rw [store] at ok
    obtain ⟨obj,readBase,step⟩ := Option.bind_eq_some_iff.mp ok
    cases obj <;> try contradiction
    all_goals
      rename_i xs
      simp only at step
      split at step
      · rename_i lt
        rw [Address.load,ih step]
        change (xs.set k v)[k]?.bind Datum.present = v.present
        rw [List.getElem?_set_self lt]
        rfl
      · contradiction
  | slice base n ih =>
    cases v <;> try contradiction
    rename_i ys
    rw [store] at ok
    obtain ⟨obj,_,next⟩ := Option.bind_eq_some_iff.mp ok
    cases obj <;> try contradiction
    all_goals
      simp only at next
      split at next
      · rename_i h
        rw [Address.load,ih next,← h.1]
        simp [Datum.present,Datum.elements]
      · contradiction
  | staticText | metadata => contradiction
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcStore
