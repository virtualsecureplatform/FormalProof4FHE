import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutFaithful

/-! # Deciding zero versus one accepted translation with arbitrary behavior on ties -/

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

local notation "Y" => Body k
local notation "signal" => StoredParity.signal (native k) (publicSamples k)

local notation "r₀" => publicSamples k
local notation "vec" => Recycle.Vec (modulus k) N
local notation "src" => Recycle.Table vec r₀
variable {m : ℕ}

open Disclosure.Selective.Counts (radixSize upWord up_product upMask reducedSignal up_norm
  radix_factor downWord down_up_low digitWeight digit_small up_gates)
open TFHE.NoiseBounds
local notation "D" => radixSize k
local notation "Z" => ZMod (radixSize k)
local notation "B" => GSWOneCircular.weight k
local notation "w" => (width k - cutoff k)
local notation "lo" => Fin (GSWOneCircular.weight k)
local notation "low" => Fin (publicSamples k) → Fin (dimension k) → Fin (GSWOneCircular.weight k)
local notation "hi" => Recycle.Table (Recycle.Vec (radixSize k) (dimension k)) (publicSamples k)
local notation "pub" => BatchTranscript Z N r₀
local notation "auxB" => BatchTranscript Z N M


local notation "T" => ZMod (radixSize k * radixSize k)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "coef" => digitWeight k ∘ GSWMixedStoredView.weight (native k) N r₀
local notation "kind" => shape (native k) N r₀

local notation "Square" => Matrix (Fin N) (Fin N) T
local notation "VectorT" => Fin N → T
local notation "NoiseT" => Edge k → T

local notation "MatE" => Matrix (Edge k) (Edge k) T
local notation "MatA" => Matrix (Edge k) (Fin N) T
local notation "E₀" => Fintype.card (Edge k)

open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled eventually_small)

noncomputable def pinCredit (G : System k → Bool) (X : System k) (n : ℕ) : ℝ :=
  if 1 < n ∨ G X = decide (n = 1) then 1 else 0

noncomputable def uniqueRate (hk : 3 ≤ k) (r : Slots k) (j : Edge k) (F G : System k → Bool) :=
  rowMean k hk r (fun s e C ↦ let X := plainCut k C s e; pinCredit k G X (pinnedLabels k j F X).card)

theorem credit_bound (j : Edge k) (F G : System k → Bool) (s : Secret k) (X : System k) :
    |pinCredit k G X (pinnedLabels k j F X).card -
      (if G X = cutParity k j F X then (1:ℝ) else 0)| ≤
      if faithful k F s X then (0:ℝ) else 1 := by
  by_cases h : faithful k F s X
  · have hh := faithful_pins k j F s X h
    rw [ite_eq_left h,cutParity,pinCredit,Nat.mod_eq_of_lt (by omega)]
    simp [not_lt.mpr hh]
  rw [ite_eq_right h,pinCredit]
  split <;> split <;> norm_num

theorem unique_bound (hk : 3 ≤ k) (r : Slots k) (j : Edge k) (F G : System k → Bool)
    (hb : 4*narrowPrecision k < D) (hf : soundTest k F (narrowPrecision k)) :
    |uniqueRate k hk r j F G - pinnedRate k hk r j F G| ≤ 2/(2:ℝ)^N := by
  rw [uniqueRate,pinnedRate]
  unfold rowMean
  simp only [← SquaredBias.expectation_sub,← Finset.expect_sub_distrib]
  apply Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.bounded
  intro s
  apply bounded_on_support
  intro e hx
  have he (l : Edge k) : (mag (rowNoise k hk r e l)).natAbs ≤ narrowPrecision k :=
    (trim_norm k hk _).trans (narrow_support_bound k _
      (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ e hx (r l)))
  refine (Finset.abs_expect_le _ _).trans ((Finset.expect_le_expect
    (fun C _ ↦ credit_bound k j F G s (plainCut k C s (rowNoise k hk r e)))).trans ?_)
  exact (table_false k (by omega) _ hb F hf s _ he).trans
    ((table_tiny k hk).trans (div_le_div_of_nonneg_right (by norm_num) (by positivity)))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
