import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutFoldHard

/-! # Agreement between full quadratic recovery and a list on star labels -/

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



noncomputable def agreementMass (hk : 3 ≤ k) (r : Slots k)
    (p : Pivot k) (L : Schedule k) (f : System k → Secret k)
    (g : Fin m → System k → Secret k) :=
  rowMean k hk r (fun s e C ↦ flag (∃ a,
    g a (cutSystem k C s e (starLabels k p L C s e)) =
      f (cutSystem k C s e (cutBits k s))))

theorem cut_equations (hk : 1 ≤ k) (C : Coefficients k) (s : Secret k) (e : NoiseT) :
    cutSystem k C s e (cutBits k s) = equations k (C - incident k) s e := by
  funext j
  refine Prod.ext rfl ?_
  simp only [cutSystem,equations,Pi.sub_apply,dotProduct_sub,cut_identity k hk]
  abel

theorem agreement_fixed (hk : 1 ≤ k) (p : Pivot k) (L : Schedule k) (f : System k → Secret k)
    (g : Fin m → System k → Secret k) (s : Secret k) (e : NoiseT)
    (he : ∀ j, (LatticeCrypto.centeredRepr (e j)).natAbs ≤ narrowPrecision k) :
    (𝔼 C, flag (∃ a, g a (cutSystem k C s e (starLabels k p L C s e)) =
      f (cutSystem k C s e (cutBits k s)))) ≤
      (𝔼 C, flag (∃ a, g a (cutSystem k C s e (starLabels k p L C s e)) = s)) +
        equationRisk k f (narrowPrecision k) := by
  have hr : equationRisk k f (narrowPrecision k) =
      𝔼 C, if decodes k f (narrowPrecision k) (C - incident k) then (0:ℝ) else 1 := by
    symm
    exact Fintype.expect_equiv (Equiv.subRight (incident k)) _ _ (fun _ ↦ rfl)
  rw [hr,← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro C _
  split
  · rename_i h
    rw [cut_equations k hk,h s e he,add_zero]
  unfold flag
  split <;> split <;> norm_num

theorem fold_agreement_bound (hk : 3 ≤ k) (r : Slots k) (p : Pivot k) (L : Schedule k)
    (f : System k → Secret k) (g : Fin m → System k → Secret k) :
    agreementMass k hk r p L f g ≤
      labelRecovery k hk r (fun s e C ↦ starLabels k p L C s e) g +
        equationRisk k f (narrowPrecision k) := by
  unfold agreementMass labelRecovery rowMean
  rw [← expectation_const ($ᵗ Secret k) (equationRisk k f (narrowPrecision k)),
    ← expectation_add]
  apply Span.mono_E
  intro s
  rw [← expectation_const (ProbComp.sampleIID (count k) (narrow k))
    (equationRisk k f (narrowPrecision k)),← expectation_add]
  unfold expectation
  apply Finset.sum_le_sum
  intro e _
  by_cases he : e ∈ support (ProbComp.sampleIID (count k) (narrow k))
  · apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    exact agreement_fixed k (by omega) p L f g s _ (fun j ↦
      (trim_norm k hk _).trans (narrow_support_bound k _
        (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ e he (r j))))
  simp [probOutput_eq_zero_of_not_mem_support he]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
