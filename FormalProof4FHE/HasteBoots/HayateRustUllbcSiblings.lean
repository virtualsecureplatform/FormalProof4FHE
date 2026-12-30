module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcSubplace

@[expose] public section
/-!
# Writes through one projection leave distinct sibling projections intact
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcSiblings

open HayateRustUllbcHeap (Heap Datum Root Address)
open HayateRustUllbc (Field)
open HayateRustUllbcStore (store load_store replace root_eq away rebuild data_fields
  present_rebuild)
open HayateRustUllbcBranchReads (present)
open HayateRustUllbcWriteIdentity (unchanged original)
open HayateRustUllbcSubplace
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {a b c d : Address} {r s : Root} {v w obj : Datum} {xs : List Datum}
    {mem post initial final : Heap} {i j k : Nat} {f g : Field}
theorem unique_form {ys : List Datum} (one : obj.fields f = some xs)
    (two : obj.fields g = some ys) : f = g := by
  cases obj <;> cases f <;> cases g <;> try contradiction
  all_goals
    simp only [Datum.fields] at one two
    split at one <;> try contradiction
    split at two <;> try contradiction
    simp_all only

theorem other_form (one : obj.fields f = some xs) (ne : f ≠ g) :
    obj.fields g = none := by
  cases h : obj.fields g with
  | none => rfl
  | some => exact (ne (unique_form one h)).elim

theorem siblings (left : Child a b) (right : Child a c) (apart : b ≠ c) :
    Separate b c := by
  intro mem post v wrote
  cases left with
  | field f k =>
    rw [store] at wrote
    obtain ⟨obj,got,exec⟩ := Option.bind_eq_some_iff.mp wrote
    obtain ⟨xs,valid,next⟩ := Option.bind_eq_some_iff.mp exec
    split at next
    · cases right with
      | field g j =>
        rw [Address.load,Address.load,load_store next,present_rebuild,got]
        by_cases h : f = g
        · subst g
          have ne : k ≠ j := fun e => apart (e ▸ rfl)
          simp only [Option.bind_eq_bind,Option.bind_some,data_fields valid,valid,
            List.getElem?_set_ne ne]
        · simp only [Option.bind_eq_bind,Option.bind_some,other_form valid h,
            other_form (data_fields valid k v) h]
      | element =>
        rw [Address.load,Address.load,load_store next,present_rebuild,got,← original valid]
        cases f <;> rfl
    · contradiction
  | element k =>
    rw [store] at wrote
    obtain ⟨obj,got,next⟩ := Option.bind_eq_some_iff.mp wrote
    cases obj <;> try contradiction
    all_goals
      simp only at next
      split at next
      · cases right with
        | field =>
          rw [Address.load,Address.load,load_store next,got]
          rfl
        | element j =>
          have ne : k ≠ j := fun e => apart (e ▸ rfl)
          simp only [Address.load,load_store next,got,Datum.present,Datum.elements,
            Option.bind_eq_bind,Option.bind_some,List.getElem?_set_ne ne]
      · contradiction
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcSiblings
