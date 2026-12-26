module
public import FormalProof4FHE.TFHE.PBSExpansionCounts
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Expansion
open Double Triple.Dormant
open Term
variable {n : ℕ} (t u x y : Term n)

/-- A gate is in the front part if both operands are primary
or occur at least twice in the unfolded expression. -/
def early := depth x = 0 ∨ 2 ≤ count t x
instance decEarly : Decidable (early t x) := by unfold early;infer_instance

def front := (pool t).filter fun x => early t (left x) ∧ early t (right x)
def back := pool t \ front t

theorem internal_front (hx : x ∈ pool t) (he : early t x) : x ∈ shared t :=
  Finset.mem_filter.mpr ⟨hx,he.resolve_left (internal t x (List.mem_toFinset.mp hx)).ne'⟩

theorem prior (hx : x ∈ nodes t) (he : early t x) (h : below y x) : early t y := by
  by_cases hy : depth y = 0
  · exact .inl hy
  exact .inr ((he.resolve_left (internal t x hx).ne').trans
    (monotone t y x (Nat.pos_of_ne_zero hy) h))

theorem covered :
    pool t ⊆ insert t (shared t ∪ ((back t).image left ∪ (back t).image right)) := by
  intro x hx
  rw [Finset.mem_insert,Finset.mem_union,Finset.mem_union]
  rcases parent t x (List.mem_toFinset.mp hx) with rfl|⟨y,hy,h⟩
  · exact Or.inl rfl
  by_cases he : early t x
  · exact Or.inr (Or.inl (internal_front t x hx he))
  have hb : y ∈ back t := by
    apply Finset.mem_sdiff.mpr
    refine ⟨List.mem_toFinset.mpr hy,fun hf => he ?_⟩
    have hp := (Finset.mem_filter.mp hf).2
    rcases h with h|h
    · rw [←h];exact hp.1
    rw [←h];exact hp.2
  exact Or.inr (Or.inr (h.imp (fun h => Finset.mem_image.mpr ⟨_,hb,h⟩)
    (fun h => Finset.mem_image.mpr ⟨_,hb,h⟩)))

theorem small :
    2*(front t).card ≤ (pool t).card + (shared t).card + 1 := by
  have h := (Finset.card_le_card (covered t)).trans ((Finset.card_insert_le _ _).trans
    (Nat.succ_le_succ ((Finset.card_union_le _ _).trans (Nat.add_le_add_left
      ((Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le
        Finset.card_image_le)) _))))
  have hl : (back t).card + (front t).card = (pool t).card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  omega

theorem half : 2*(front t).card ≤ 2^depth t :=
  (small t).trans ((Nat.succ_le_succ (capacity t)).trans (size t))
end Circuit.Expansion
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
