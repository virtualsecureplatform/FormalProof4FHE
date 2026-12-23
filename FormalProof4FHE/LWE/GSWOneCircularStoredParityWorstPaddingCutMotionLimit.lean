import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutMotionRate

/-! # A necessary response to changing the shared body -/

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
namespace Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual.Interpolation.Motion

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


local notation "Active" => {j : Edge k // live k l j}
local notation "Vec" => Fin (dimension l) → T
local notation "Plans" => (Fin (dimension l) → T) → Trial k l
open Rounded
open Rounded.Adaptive (left right)

variable (ρ : Flood)
local notation "wide" => ProbComp.sampleIID (count l) (ρ.sample l)

open Rounded.Adaptive (reroute move)

local notation "Event" => Secret l → (Err) → Secret l → (Err) → Pad l → ℝ

local notation "tol" => tolerance k
local notation "lhsBit" i:arg => left k l i
local notation "rhsBit" i:arg => right k l i

theorem necessary (hk : 1 ≤ k) (h : Room) (i : Active) (F : TrialRow) :
    1/2 ≤ avg ρ (motion k h i F) +
      2*(avg ρ (lowerError k h i F) + avg ρ (upperError k h i F)) := by
  have hh := mean_le ρ (count_moves k hk h i F)
  rw [fair,mean_add,mean_add,pivot_eq,← two_mul] at hh
  unfold errors at hh
  rw [mean_add] at hh
  exact hh

def fixedMask (h : Room) (F : TrialRow) :=
  ∀ Y Z₀ : Batch l, Y.1 = Z₀.1 → part k h (F Y) = part k h (F Z₀)

theorem fixed_zero (hk : 1 ≤ k) (h : Room) (i : Active) (F : TrialRow)
    (hf : fixedMask k h F) : avg ρ (motion k h i F) = 0 := by
  have hz (s : Secret l) (e : Err) (t : Secret l) (u : Err) (A : Pad l) :
      motion k h i F s e t u A = 0 := by
    apply ite_eq_right
    rintro ⟨he,ha⟩
    have hu := hf _ _ (same_matrix _ _ (ordered k i) A s t e u he)
    rw [large,hu,sub_self,dotProduct_zero] at ha
    have hn : (mag (0:T)).natAbs = 0 := by
      simp [LatticeCrypto.centeredRepr_eq_valMinAbs]
    rw [hn,zero_add] at ha
    exact (scale_gap k hk).1.not_ge ha
  simp only [avg,hz,Finset.expect_const Finset.univ_nonempty,expectation_const]

theorem quarter (hk : 1 ≤ k) (h : Room) (i : Active) (F : TrialRow)
    (hf : fixedMask k h F) :
    1/4 ≤ avg ρ (lowerError k h i F) + avg ρ (upperError k h i F) := by
  have hm := necessary k ρ hk h i F
  rw [fixed_zero k ρ hk h i F hf] at hm
  linarith

theorem required (hk : 1 ≤ k) (h : Room) (i : Active) (F : TrialRow)
    (ha : avg ρ (lowerError k h i F) + avg ρ (upperError k h i F) ≤ quota l / 4) :
    1/2 - quota l / 2 ≤ avg ρ (motion k h i F) := by
  linarith only [ha,necessary k ρ hk h i F]

end Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual.Interpolation.Motion

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
