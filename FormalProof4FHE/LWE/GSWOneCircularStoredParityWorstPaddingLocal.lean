import FormalProof4FHE.LWE.GSWOneCircularMaskTransportFloodFamily
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstProbeSpanPairs

/-! # Conditional success after adding fresh noise to arbitrary masks -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "S" => StoredParity.Circuit.wires k
local notation "V" => View k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "raw" => batch (modulus k) N M W

open Filter
variable (f : Guess k)

abbrev Pad (i : ℕ) := Matrix (Fin (dimension i)) (Fin (count i)) (ZMod (modulus i))
local notation "Y" => Body k
local notation "signal" => StoredParity.signal (native k) (publicSamples k)

variable (s : Secret k) (A : Pad k)

def correct (e : Y) :=
  f (save (A,binaryEmbed s ᵥ* A + signal s + e)) = s

noncomputable def localScore (e : Y) :=
  expectation (ProbComp.sampleIID M (fresh k)) fun d ↦
    if correct k f s A (e + d) then (1:ℝ) else 0

theorem local_bounds (e : Y) :
    0 ≤ localScore k f s A e ∧ localScore k f s A e ≤ 1 := by
  constructor
  · unfold localScore expectation
    exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (by dsimp only; split <;> norm_num)
  conv_rhs => rw [← expectation_const (ProbComp.sampleIID M (fresh k)) (1:ℝ)]
  apply Span.mono_E
  intro d
  split <;> norm_num

theorem mean_local : (𝔼 A : Pad k, localScore k f s A 0) = score k f s := by
  rw [score,chance,← RandomCheck.indicator,expectation_map]
  simp only [fixedRealView,GSWBinaryRandomization.realView,Span.bind_E,expectation_pure,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  apply Finset.expect_congr rfl
  intro B _
  apply congrArg (expectation _)
  funext d
  simp only [zero_add,correct]
  exact if_congr Iff.rfl rfl rfl

def Small (B : ℕ) (e : Y) := ∀ j, (LatticeCrypto.centeredRepr (e j)).natAbs ≤ B

noncomputable def tax (B : ℕ) := Reduction.loss M (wideRadius k) (retries k) B

theorem local_shift (B : ℕ) (e : Y) (he : Small k B e) :
    localScore k f s A 0 ≤ localScore k f s A e + tax k B := by
  let χ := ProbComp.sampleIID M (fresh k)
  let t := fun d : Y ↦ (pure (decide (correct k f s A d)) : ProbComp Bool)
  have hd := (abs_probOutput_toReal_sub_le_tvDist
    (χ >>= t) (((fun d : Y ↦ e + d) <$> χ) >>= t)).trans
    (tvDist_bind_right_le t _ _)
  rw [tvDist_comm] at hd
  have ht : tvDist ((fun d : Y ↦ e + d) <$> χ) χ ≤ tax k B := by
    apply (FiniteProduct.tvDist_add_fin_mOfFn_le_sum M (fresh k) e).trans
    unfold tax Reduction.loss
    refine le_trans (b := ∑ _ : Fin M, ((B : ℝ) / (2 * wideRadius k + 1) +
      2 * (1 / 2 : ℝ) ^ retries k)) ?_ (by simp [mul_add])
    refine Finset.sum_le_sum fun j _ ↦
      (UniformInterval.sample_shift_le_centered _ _ _ _).trans ?_
    have := he j
    gcongr
  have hh := (le_abs_self _).trans (hd.trans ht)
  rw [PartialSearch.event,PartialSearch.event,expectation_map] at hh
  simp only [t,probOutput_pure] at hh
  unfold localScore
  simp only [zero_add]
  apply sub_le_iff_le_add'.mp
  simpa [apply_ite ENNReal.toReal,χ] using hh

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
