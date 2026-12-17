import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSlopeCorrect

/-! # Acceptance of the reconstructed trial on uniform batches -/

open OracleComp Matrix Filter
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
open Disclosure.Selective.Counts (radixSize)
local notation "D" => radixSize k
local notation "Z" => ZMod (radixSize k)
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "w" => (width k - cutoff k)
local notation "ww" => (w+w)
local notation "r₀" => publicSamples k
local notation "Tbl" => Recycle.Table (Recycle.Vec (radixSize k) (dimension k)) (publicSamples k)
local notation "pub" => BatchTranscript Z N r₀
local notation "mag" => LatticeCrypto.centeredRepr
open TFHE.NoiseBounds
namespace Mini.Remix.Roll.Wet.Public.Slope

variable {l : ℕ}
local notation "n" => dimension l
local notation "R" => ZMod (modulus l)
local notation "raw" => batch (modulus l) (dimension l) (count l) (width l)
local notation "draw" => Pair.instanceDraw (dimension l) (count l) (narrow l)
local notation "vec" => Recycle.Vec (modulus l) (dimension l)
local notation "Tape" => Recycle.Coins (count l) (count l)
local notation "Room" => LayoutFit k l (publicSamples k)
local notation "Err" => Fin (count l) → R
local notation "TrialRow" => Batch l → Equation k
local notation "E₀" => Fintype.card (Edge k)


local notation "Family" => T → Trial k l
local notation "Offset" => Secret l → Batch l → T
local notation "starts" m:arg q:arg => Fin (m*q) → T
local notation "wReal" => ((w:ℕ):ℝ)


def accepts (f : Family) (Y : Batch l) (a : T) := (f a).accept Y = true
def answers (f : Family) (Y : Batch l) (a : T) := (f a).answer Y

noncomputable def trial (m q : ℕ) (f : Family) (X : starts m q) : Trial k l :=
  ⟨fun Y ↦ decide (¬missing k m q (accepts k f Y) X),
    fun Y ↦ reconstruct k m q (accepts k f Y) X (answers k f Y)⟩

noncomputable def mass (m : ℕ) (f : Family) :=
  𝔼 Y, flag (2 ≤ (m:ℝ)*(𝔼 a, flag (accepts k f Y a)))

theorem uniform_expand (f : Batch l → Bool) :
    uniformRate f = 𝔼 Y, flag (f Y = true) := by
  simp only [uniformRate,Extrapolate.score,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  apply Finset.expect_congr rfl
  intro Y _
  cases h : f Y <;> simp [testBit,flag,h]

theorem acceptance (m q : ℕ) (f : Family) :
    mass k m f ≤ (𝔼 X, uniformRate (trial k m q f X).accept) + wReal*(1/2:ℝ)^q := by
  simp only [uniform_expand,trial,decide_eq_true_eq]
  rw [Finset.expect_comm,← Finset.expect_const (ι := Batch l) Finset.univ_nonempty
    (wReal*(1/2:ℝ)^q),← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro Y _
  have he (X : starts m q) : flag (¬missing k m q (accepts k f Y) X) =
      1-flag (missing k m q (accepts k f Y) X) := by
    by_cases hx : missing k m q (accepts k f Y) X <;> simp [flag,hx]
  rw [flag]
  split
  next hd =>
    simp only [he,Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty]
    linarith only [miss_bound k m q (accepts k f Y) hd]
  apply add_nonneg _ (by positivity)
  apply Finset.le_expect Finset.univ_nonempty
  intro X _
  unfold flag
  split <;> norm_num

end Mini.Remix.Roll.Wet.Public.Slope

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
