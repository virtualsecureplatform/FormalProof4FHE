import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutMotionGap

/-! # A quantitative change in the output mask under a body shift -/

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

local notation "tol" => tolerance k
local notation "lhsBit" i:arg => left k l i
local notation "rhsBit" i:arg => right k l i

theorem scale_gap (hk : 1 ≤ k) :
    4*tol < D ∧ (mag (D:T)).natAbs = D := by
  have hh : 4*tol < D := by
    rw [Disclosure.Selective.Counts.radix_size k hk,tolerance,show 4 = 2^2 by decide,← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by unfold scale; omega)
  have hD : 4 < D := lt_of_le_of_lt (by unfold tolerance; exact Nat.le_mul_of_pos_right _ (by positivity)) hh
  have hb : D+D ≤ D*D := by nlinarith
  refine ⟨hh,?_⟩
  rw [LatticeCrypto.centeredRepr_eq_valMinAbs,ZMod.valMinAbs_natAbs_eq_min,
    ZMod.val_natCast_of_lt (show D < D*D from by omega)]
  omega

theorem apart (hk : 1 ≤ k) (z z' : T) (b : Bool)
    (ha : (mag (z - if b then (D:T) else 0)).natAbs ≤ tol+tol)
    (hb : (mag (z' - if !b then (D:T) else 0)).natAbs ≤ tol+tol) :
    D ≤ (mag (z'-z)).natAbs + 4*tol := by
  have aux (x y : T) (hx : (mag x).natAbs ≤ tol+tol)
      (hy : (mag (y - (D:T))).natAbs ≤ tol+tol) :
      D ≤ (mag (y-x)).natAbs + 4*tol := by
    have he := centeredRepr_sub_natAbs_le (y-x) (y-(D:T)-x)
    rw [show y-x-(y-(D:T)-x) = (D:T) by abel,(scale_gap k hk).2] at he
    have ht := centeredRepr_sub_natAbs_le (y-(D:T)) x
    omega
  cases b <;> simp at ha hb
  · exact aux z z' ha hb
  rw [← neg_sub z z',LatticeCrypto.centeredRepr_natAbs_neg]
  exact aux z' z hb ha

def jointOK (h : Room) (i : Active) (s t : Secret l) (y : Equation k) :=
  Roll.accurate k h i.val (clear (lhsBit i) s) y ∧
  Roll.accurate k h i.val (raised (lhsBit i) t) y

def large (h : Room) (i : Active) (s t : Secret l) (y y' : Equation k) :=
  D ≤ (mag (dotProduct (direction k (lhsBit i) s t) (part k h y' - part k h y))).natAbs + 4*tol

theorem movement (hk : 1 ≤ k) (h : Room) (i : Active) (s t : Secret l)
    (he : s (rhsBit i) = t (rhsBit i)) (y y' : Equation k)
    (ha : jointOK k h i s t y)
    (hb : jointOK k h i (toggle (rhsBit i) s) (toggle (rhsBit i) t) y') :
    large k h i s t y y' := by
  have hx := gap k hk h i _ _ _ ha.1 ha.2
  have hy := gap k hk h i _ _ _ hb.1 hb.2
  rw [unchanged k _ _ (ordered k i) _ _ he] at hy
  rw [large,dotProduct_sub]
  apply apart k hk _ _ (t (rhsBit i))
  · simpa [binaryEmbed,mul_ite] using hx
  simpa [binaryEmbed,mul_ite,toggle] using hy

end Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual.Interpolation.Motion

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
