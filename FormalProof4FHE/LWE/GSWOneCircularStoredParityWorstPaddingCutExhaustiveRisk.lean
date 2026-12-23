import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutExhaustive

/-! # A uniform bound for the exhaustive consistency reader -/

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


theorem exhaustive_risk (hk : 3 ≤ k) (b : ℕ) (hb : (4*(2*b)+2)*2 ≤ radixSize k) :
    cutRisk k (exhaustiveCut k b) b ≤ 1/(2:ℝ)^N := by
  let G := fun (z : Secret k × Secret k) C ↦
    if z.1 ≠ z.2 ∧ maskNear k z.1 z.2 (2*b) C then (1:ℝ) else 0
  refine le_trans (b := 𝔼 C, ∑ z, G z C) (Finset.expect_le_expect ?_) ?_
  · intro C _
    have hn (z) (_ : z ∈ Finset.univ) : 0 ≤ G z C := by unfold G; split <;> norm_num
    split
    · exact Finset.sum_nonneg hn
    rename_i hh
    have hx := mt (exhaustive_reads k (by omega) b (by omega) C) hh
    push Not at hx
    obtain ⟨s,t,hne,ht⟩ := hx
    refine le_trans ?_ (Finset.single_le_sum hn (Finset.mem_univ (s,t)))
    simp [G,hne,ht]
  rw [Finset.expect_sum_comm]
  refine le_trans (b := ∑ _z : Secret k × Secret k, (1:ℝ)/2^E₀)
    (Finset.sum_le_sum ?_) (le_trans ?_ (table_tiny k hk))
  · rintro ⟨s,t⟩ _
    by_cases he : s = t
    · simp [G,he]
    simpa only [G,he,ne_eq,not_false_eq_true,true_and] using near_small k s t he (2*b) hb
  simp [tableCost,packCost,Secret,mul_assoc]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
