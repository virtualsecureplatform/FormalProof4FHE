import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSlopeGateSize

/-! # It suffices to answer a noticeable fraction of uniform weights and batches -/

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
namespace Mini.Remix.Roll.Wet.Public.Slope.Gates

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


variable {m q b : ℕ}
local notation "L" => (m*q*(m*m))
local notation "Test" f:arg Y:arg => accepts k f Y


noncomputable def mean (f : Family) :=
  𝔼 Y, 𝔼 a, flag (accepts k f Y a)

theorem mean_bound (f : Family) (a m : ℕ) (hm : 4*a ≤ m) :
    (a:ℝ)*mean k f ≤ (a:ℝ)*mass k m f + 1/2 := by
  unfold mean mass
  rw [Finset.mul_expect,Finset.mul_expect,
    ← Finset.expect_const (ι := Batch l) Finset.univ_nonempty ((1:ℝ)/2),← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro Y _
  let p := 𝔼 z, flag (accepts k f Y z)
  have hn : 0 ≤ p := by
    apply Finset.le_expect Finset.univ_nonempty
    intro z _
    unfold flag
    split <;> norm_num
  have hu : p ≤ 1 := by
    apply Finset.expect_le Finset.univ_nonempty
    intro z _
    unfold flag
    split <;> norm_num
  change (a:ℝ)*p ≤ (a:ℝ)*flag (2 ≤ (m:ℝ)*p) + 1/2
  unfold flag
  split
  · linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg a)]
  next h =>
    have ht : 4*(a:ℝ) ≤ m := by exact_mod_cast hm
    linarith only [h,mul_le_mul_of_nonneg_right ht hn]

noncomputable def lengthPoly (A : Polynomial ℕ) := 4*A+1

def average (ρ : Flood) (h : Room) (a b : ℕ) :=
  ∃ (i : {j : Edge k // live k l j}) (f : Family) (C : Offset),
    (∀ z, Cheap k (f z) b) ∧ 1 ≤ (a:ℝ)*(mean k f -
      4*(8*(n:ℝ)^2)*(queries k (4*a+1) k * riskAt k ρ h i.val f C))

end Mini.Remix.Roll.Wet.Public.Slope.Gates

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
