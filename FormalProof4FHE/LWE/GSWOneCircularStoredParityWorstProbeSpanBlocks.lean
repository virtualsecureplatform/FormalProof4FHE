import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstProbeSpanTriples

/-! # Avoiding a draw-dependent family of triples -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable {n : ℕ} (F : Prediction.Bits n → Prediction.Bits n)
def blocks (n r : ℕ) := (Finset.univ : Finset (Fin n)).powersetCard r

theorem block_count (n r : ℕ) : (blocks n r).card = n.choose r := by
  rw [blocks,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]

theorem containing (r : ℕ) (U : Finset (Fin n)) (hu : U.card = 3) :
    ((blocks n r).filter (U ⊆ ·)).card ≤ (n-3).choose (r-3) := by
  let T := (blocks n r).filter (U ⊆ ·)
  have h : T.image (fun A ↦ A \ U) ⊆ Uᶜ.powersetCard (r-3) := by
    intro B hB
    obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨hb,hs⟩ := Finset.mem_filter.mp hA
    refine Finset.mem_powersetCard.mpr ⟨?_,?_⟩
    · intro i hi
      exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2
    rw [Finset.card_sdiff_of_subset hs,hu,(Finset.mem_powersetCard.mp hb).2]
  have hi : Set.InjOn (fun A ↦ A \ U) (T : Set (Finset (Fin n))) := by
    intro A ha B hb he
    have hs := (Finset.mem_filter.mp ha).2
    have ht := (Finset.mem_filter.mp hb).2
    change A \ U = B \ U at he
    exact (Finset.sdiff_union_of_subset hs).symm.trans
      ((congrArg (· ∪ U) he).trans (Finset.sdiff_union_of_subset ht))
  have hm := Finset.card_le_card h
  rw [Finset.card_image_of_injOn hi,Finset.card_powersetCard,Finset.card_compl,
    Fintype.card_fin,hu] at hm
  exact hm

def sparse (r : ℕ) := 2 * ((triples F).card * (n-3).choose (r-3)) ≤ n.choose r

theorem many_clean (r : ℕ) (hs : sparse F r) :
    (blocks n r).card ≤ 2 * ((blocks n r).filter (clean F)).card := by
  let Z := fun U : Finset (Fin n) ↦ (blocks n r).filter (U ⊆ ·)
  have hb : (blocks n r).filter (fun A ↦ ¬clean F A) ⊆ (triples F).biUnion Z := by
    intro A hA
    obtain ⟨ha,hc⟩ := Finset.mem_filter.mp hA
    unfold clean at hc
    push Not at hc
    obtain ⟨U,hU,hu⟩ := hc
    exact Finset.mem_biUnion.mpr ⟨U,hU,Finset.mem_filter.mpr ⟨ha,hu⟩⟩
  have hc := (Finset.card_le_card hb).trans Finset.card_biUnion_le
  have ht := hc.trans (Finset.sum_le_sum (fun U hU ↦ containing r U
    (Finset.mem_filter.mp hU).2.1))
  rw [Finset.sum_const,smul_eq_mul] at ht
  have hh := Finset.card_filter_add_card_filter_not (s := blocks n r) (clean F)
  rw [block_count] at hh ⊢
  unfold sparse at hs
  omega

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
