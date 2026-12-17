import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutProbeDecoder

/-! # A density bound for simultaneous decoding -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate

variable (k : ℕ)

variable {n m d : ℕ}



open Disclosure.Selective.Counts (radixSize)
open TFHE.NoiseBounds
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "NoiseT" => Edge k → T
local notation "N" => dimension k
local notation "E₀" => Fintype.card (Edge k)



theorem column_density (hk : 3 ≤ k) (b l : ℕ)
    (hb : (4*(2*b)+2)*2 ≤ radixSize k)
    (P R : Coefficients k → Prop) [DecidablePred P] [DecidablePred R]
    (h : ∀ A, distinctMasks k b A → P A →
      (∀ i : Fin N, ∃ a : Fin l, P (A + (a.val+1) • probeColumn k i)) → R A) :
    (𝔼 A, if R A then (0:ℝ) else 1) ≤
      (𝔼 A, if P A then (0:ℝ) else 1) + 1/(2:ℝ)^N + (N:ℝ)/((l:ℝ)+1) := by
  let H := fun (i : Fin N) A ↦ if isolatedAt P (probeColumn k i) l A then (1:ℝ) else 0
  have hu : (𝔼 A, ∑ i, H i A) ≤ (N:ℝ)/((l:ℝ)+1) := by
    rw [Finset.expect_sum_comm]
    refine le_trans (b := ∑ _i : Fin N, 1/((l:ℝ)+1)) (Finset.sum_le_sum
      (fun i _ ↦ isolated_density P (probeColumn k i) l)) ?_
    simp [div_eq_mul_inv]
  refine le_trans ?_ (add_le_add (add_le_add le_rfl (distinct_masks_bound k hk b hb)) hu)
  rw [← Finset.expect_add_distrib,← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro A _
  have hn (i) (_ : i ∈ Finset.univ) : 0 ≤ H i A := by unfold H; split <;> norm_num
  have hs := Finset.sum_nonneg hn
  by_cases ha : distinctMasks k b A
  · rw [ite_eq_left ha,add_zero]
    by_cases hp : P A
    · rw [ite_eq_left hp,zero_add]
      by_cases hr : R A
      · rwa [ite_eq_left hr]
      rw [ite_eq_right hr]
      have hi' := mt (h A ha hp) hr
      push Not at hi'
      obtain ⟨i,hi'⟩ := hi'
      exact (show 1 ≤ H i A from le_of_eq (ite_eq_left
        (show isolatedAt P (probeColumn k i) l A from ⟨hp,hi'⟩)).symm).trans
          (Finset.single_le_sum hn (Finset.mem_univ i))
    rw [ite_eq_right hp]
    split <;> linarith
  rw [ite_eq_right ha]
  split <;> split <;> linarith

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
