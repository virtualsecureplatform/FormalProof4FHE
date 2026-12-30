module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcSiblings

@[expose] public section
/-!
# Synchronizing one writable location preserves all matches with the final heap
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcSynchronize

open HayateRustUllbcHeap (Heap Datum Root Address)
open HayateRustUllbc (Field)
open HayateRustUllbcStore (store load_store replace root_eq away rebuild data_fields
  present_rebuild)
open HayateRustUllbcBranchReads (present)
open HayateRustUllbcWriteIdentity (unchanged original)
open HayateRustUllbcSubplace
open HayateRustUllbcSiblings (siblings)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {a b c d : Address} {r s : Root} {v w obj : Datum} {xs : List Datum}
    {mem post initial final : Heap} {i j k : Nat} {f g : Field}
theorem from_root (r : Root) (u : Usable b) :
    Below (.root r) b ∨ Separate (.root r) b := by
  induction u with
  | root s =>
    by_cases h : r = s
    · subst s; exact .inl .here
    · exact .inr (distinct h)
  | next _ step ih =>
    rcases ih with sub | other
    · exact .inl (.next sub step)
    · exact .inr (other.right (.next .here step))

theorem compare_places (u : Usable a) (v : Usable b) :
    Below a b ∨ Below b a ∨ Separate a b := by
  induction u with
  | root r =>
    rcases from_root r v with h | h
    · exact .inl h
    · exact .inr (.inr h)
  | @next a c _ step ih =>
    rcases ih with sub | over | other
    · rcases sub.first with rfl | ⟨d,first,rest⟩
      · exact .inr (.inl (.next .here step))
      by_cases eq : c = d
      · subst d; exact .inl rest
      · exact .inr (.inr (Separate.right (siblings step first eq) rest))
    · exact .inr (.inl (.next over step))
    · exact .inr (.inr (other.left step))

theorem loaded (ok : Usable a) (h : a.load mem = some v) :
    v.present = some v := by
  cases ok with
  | root =>
    rw [Address.load] at h
    exact (congrArg Datum.present (present h).symm).trans h
  | next _ step =>
    cases step <;> rw [Address.load] at h
    all_goals
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      exact (congrArg Datum.present (present h).symm).trans h

/-- With only field and element projections, copying one part of the final
    heap preserves all existing agreements. This includes absent values.
    Overlapping slice views have a separate proof for successful reads. -/
theorem synchronized (usable : Usable a) (place : Usable b) (wrote : store mem a v = some post)
    (target : a.load final = some v) (already : b.load mem = b.load final) :
    b.load post = b.load final := by
  rcases compare_places usable place with contains | within | away
  · exact contains.loads ((load_store wrote).trans ((loaded usable target).trans target.symm))
  · rw [unchanged wrote ((within.loads already).trans target),already]
  · exact (away wrote).trans already
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcSynchronize
