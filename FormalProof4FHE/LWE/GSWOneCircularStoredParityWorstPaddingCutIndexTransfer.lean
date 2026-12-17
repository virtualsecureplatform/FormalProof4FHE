import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutIndexBudget

/-! # Transport the smaller noise distribution into the original error box -/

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

local notation "Z" => ZMod (radixSize k)

local notation "D" => radixSize k

open Restriction Extrapolate
open Tangent.Clique.Direct.MaskCell.Block (Dimension.expand Dimension.prep)
open ProbeSpan (Order disclose)
local notation "M₀" => count k
local notation "Q₀" => modulus k
local notation "extBits" => Prediction.Bits (N-d)

open Disclosure.Selective.Counts (ticket_embed share share_lower)
open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (eventually_small scaled)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "BoxVec" => Fin (Fintype.card (Edge k)) → T

open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable {ℓ : ℕ}
local notation "ww" => ((width k - cutoff k)+(width k - cutoff k))
local notation "R" => ZMod (modulus ℓ)
local notation "M" => (count ℓ + count ℓ)
local notation "Big" => BatchTranscript R N M
local notation "Pads" => Masks (modulus ℓ) N M
local notation "Err" => Fin M → R
local notation "Places" => Edge k ↪ Fin M

private theorem cross_commute_basic {α β : Type} [Fintype α] [Fintype β]
    (P : ProbComp α) (Q : ProbComp β) (F : α → β → ℝ) :
    expectation P (fun x ↦ expectation Q (F x)) =
      expectation Q (fun y ↦ expectation P (fun x ↦ F x y)) := by
  simp only [expectation,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact mul_left_comm _ _ _

private theorem precision_le (hℓ : ℓ ≤ k) : narrowPrecision ℓ ≤ narrowPrecision k := by
  unfold narrowPrecision scale
  gcongr

set_option maxHeartbeats 600000 in
theorem cross_basic_event_transfer (hk : ww ≤ width ℓ) (hℓ : ℓ ≤ k) (a : Places) (r : ℕ) (G : Secret k → System k → Prop) :
    Disclosure.Selective.Counts.share E₀ r (narrowPrecision k+0) *
      (𝔼 s : Secret k, 𝔼 A, 𝔼 x, flag (G s (basicRows k A s (fun j ↦ (integerBox k r x j : T))))) ≤
    expectation (boxLaw k (r+(narrowPrecision k+0))) (fun x ↦
      cross_rowMean k hk a (fun s e A ↦ flag (G s (basicRows k A s (e + unpackBox k x))))) := by
  have heq : (𝔼 s : Secret k, 𝔼 A, 𝔼 x, flag (G s (basicRows k A s
        (fun j ↦ (integerBox k r x j : T))))) =
      expectation ($ᵗ Secret k) (fun s ↦ 𝔼 A, expectation (boxLaw k r) (fun x ↦
        flag (G s (basicRows k A s (unpackBox k x))))) := by
    rw [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
    apply Finset.expect_congr rfl
    intro s _
    apply Finset.expect_congr rfl
    intro A _
    exact integer_law k r (fun e ↦ flag (G s (basicRows k A s e)))
  rw [heq]
  unfold cross_rowMean
  rw [cross_commute_basic,← expectation_const_mul]
  apply Span.mono_E
  intro s
  rw [cross_commute_basic,Finset.mul_expect]
  refine le_trans (expectation_const (ProbComp.sampleIID M (narrow ℓ)) _).symm.le ?_
  unfold expectation
  apply Finset.sum_le_sum
  intro e _
  by_cases he : e ∈ support (ProbComp.sampleIID M (narrow ℓ))
  · apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    simp only [Finset.mul_expect]
    rw [← Finset.expect_sum_comm]
    apply Finset.expect_le_expect
    intro A _
    have hz : inBox k 0 0 := by
      intro j
      simpa using (centeredRepr_natCast_natAbs_le (q := D*D) 0)
    have hb : inBox k (narrowPrecision k) (cross_rowNoise k hk a e) := by
      intro j
      exact (cross_trim_norm k hk _).trans ((narrow_support_bound ℓ _
        (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ e he (a j))).trans (precision_le k hℓ))
    have ht := box_slice k r 0 _ _ hb hz (fun x ↦ flag (G s (basicRows k A s x)))
      (by intro x; unfold flag; split <;> norm_num)
    simpa only [zero_add,expectation] using ht
  simp [probOutput_eq_zero_of_not_mem_support he]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
