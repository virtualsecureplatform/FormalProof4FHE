module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcBranchReads

@[expose] public section
/-!
# Writing the same Rust value through a projected place preserves the whole heap
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcWriteIdentity

open HayateRustUllbcHeap (Heap Datum Root Address)
open HayateRustUllbc (Field)
open HayateRustUllbcStore (store load_store replace root_eq away rebuild data_fields
  present_rebuild)
open HayateRustUllbcBranchReads (present)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {a b c d : Address} {r s : Root} {v w obj : Datum} {xs : List Datum}
    {mem post initial final : Heap} {i j k : Nat} {f g : Field}
theorem original (ok : obj.fields f = some xs) : rebuild f xs = obj := by
  cases obj <;> cases f <;> try contradiction
  all_goals
    simp only [Datum.fields] at ok
    split at ok
    · cases ok
      first | rfl | rename_i h; obtain ⟨rfl,rfl⟩ := h; rfl
    · contradiction

theorem same_slot (loaded : xs[k]?.bind Datum.present = some v) : xs.set k v = xs := by
  obtain ⟨x,h,got⟩ := Option.bind_eq_some_iff.mp loaded
  rw [present got] at h
  apply List.ext_getElem?
  intro j
  by_cases eq : k = j
  · subst j
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp h
    rw [List.getElem?_set_self lt,h]
  · exact List.getElem?_set_ne eq

theorem replacement (mem : Heap) (r : Root) : replace mem r (mem r) = mem := by
  funext s
  by_cases h : s = r
  · subst s; exact root_eq _ _ _
  · exact away h

theorem unchanged (wrote : store mem a v = some post) (read : a.load mem = some v) :
    post = mem := by
  induction a generalizing v with
  | root r =>
    rw [Address.load] at read
    rw [← present read] at wrote
    cases r <;> first | contradiction | cases wrote; exact replacement _ _
  | field base f k ih =>
    rw [store] at wrote
    obtain ⟨obj,got,exec⟩ := Option.bind_eq_some_iff.mp wrote
    obtain ⟨xs,valid,next⟩ := Option.bind_eq_some_iff.mp exec
    simp only [Address.load,got,valid,Option.bind_eq_bind,Option.bind_some] at read
    split at next
    · rw [same_slot read,original valid] at next
      exact ih next got
    · contradiction
  | element base k ih =>
    rw [store] at wrote
    obtain ⟨obj,got,next⟩ := Option.bind_eq_some_iff.mp wrote
    cases obj <;> try contradiction
    all_goals
      simp only [Address.load,got,Datum.elements,Option.bind_eq_bind,Option.bind_some] at read
      simp only at next
      split at next
      · rw [same_slot read] at next
        exact ih next got
      · contradiction
  | slice base n ih =>
    cases v <;> try contradiction
    rw [store] at wrote
    obtain ⟨obj,got,next⟩ := Option.bind_eq_some_iff.mp wrote
    cases obj <;> try contradiction
    all_goals
      simp only at next
      split at next
      · rename_i h
        simp only [Address.load,got,Datum.elements,Option.bind_eq_bind,Option.bind_some,
          ite_eq_left h.2,Option.some.injEq,Datum.array.injEq] at read
        rw [← read,List.take_append_drop] at next
        exact ih next got
      · contradiction
  | metadata | staticText => contradiction
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcWriteIdentity
