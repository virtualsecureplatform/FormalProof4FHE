import FormalProof4FHE.LWE.GSWOneCircularGridPrecisionCoordinates

/-! # Exact number of bits needed for a uniform change -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.GridPrecision

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Extrapolate (score)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

open NativeHints (observeBody translated)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open FreshLabels (Kernel)
open AffineRelations (group terms IsRelation)
open ClassRank (Directions includeShift Supports Fits Energy gap Secure)
open FreshEntropy (reserve Source)
open NativeHints (address relevant body upperPart penalty erase_lower)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open RelationNoise (coefficient)
open Finsupp (linearCombination)
open UpperClass (fiber phase)
open ParityGrid (Layout through)
open GridMoments (table supportAt layer)
open NativeHints (expose)
open NativeCarry (shift)
open GridMoments (monomial character moment sign mass bit)
open AffineRelations (point)
open ParityGrid (seed encode)
open GridLift (offset high)
open GridMoments (residual)
open NativeHints (baseLevel)

section

variable (k t r : ℕ)

def bits :=
  ∑ j ∈ Finset.range (2*r+1), t.choose j * precision k r j

theorem count_bits :
    ∑ T : Finset (Fin t), precision k r T.card = bits k t r := by
  let U := (Finset.univ : Finset (Fin t))
  let S := U.powerset.filter (fun T ↦ T.card ≤ 2*r)
  have he : ∑ T : Finset (Fin t), precision k r T.card = ∑ T ∈ S, precision k r T.card := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun T _ hT ↦ ?_
    have h : ¬ T.card ≤ 2*r := by simpa [S,U] using hT
    exact ite_eq_right fun hh ↦ h hh.2
  have hh : ∀ T ∈ S, T.card ∈ Finset.range (2*r+1) :=
    fun T ht ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp ht).2)
  rw [he,← Finset.sum_fiberwise_of_maps_to hh]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ 2*r := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hs : S.filter (fun T ↦ T.card = j) = U.powersetCard j := by
    ext T
    simp only [S,Finset.mem_filter,Finset.mem_powerset,Finset.mem_powersetCard]
    exact ⟨fun h ↦ ⟨h.1.1,h.2⟩,fun h ↦ ⟨⟨h.1,h.2.trans_le hj'⟩,h.2⟩⟩
  rw [hs]
  calc
    _ = ∑ _T ∈ U.powersetCard j, precision k r j :=
      Finset.sum_congr rfl fun T hT ↦ congrArg (precision k r) (Finset.mem_powersetCard.mp hT).2
    _ = _ := by simp [U,Finset.card_powersetCard]

theorem words_card : Fintype.card (Words k t r) = 2^bits k t r := by
  unfold Words
  rw [Fintype.card_pi]
  simp only [ZMod.card,Finset.prod_pow_eq_pow_sum,count_bits]

theorem four : bits k t 4 =
    t.choose 5 * (width k - (cutoff k+3)) + t.choose 6 * (width k - (cutoff k+4)) +
    t.choose 7 * (width k - (cutoff k+5)) + t.choose 8 * (width k - (cutoff k+6)) := by
  norm_num [bits,Finset.sum_range_succ,precision]

end

section

variable (k : ℕ)
variable {t a : ℕ} (ι : Layout (dimension k) t (a+2)) (l : Bits (dimension k))

theorem exact_card :
    Fintype.card (Directions k (phase k) (fiber k ι l)) = 2^bits k t (a+2) :=
  (Fintype.card_congr (parameters k ι l).toEquiv.symm).trans (words_card k t (a+2))

end

end FormalProof4FHE.LWE.GSWOneCircular.GridPrecision
