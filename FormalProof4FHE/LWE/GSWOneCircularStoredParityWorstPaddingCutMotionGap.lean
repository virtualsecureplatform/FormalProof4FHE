import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutMotionShift

/-! # The projection forced by the difference of the two planted secrets -/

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

def direction (o : Fin n) (s t : Secret l) : Vec :=
  binaryEmbed (clear o s) - binaryEmbed (raised o t)

theorem unchanged (o j : Fin n) (hj : j ≠ o) (s t : Secret l) (he : s j = t j) :
    direction k o (toggle j s) (toggle j t) = direction k o s t := by
  rw [direction,commute o j hj,commute_up o j hj,direction]
  have hu : raised o t j = t j := by simp [raised,toggle,hj,at_other o j hj]
  funext a
  by_cases ha : a = j <;> simp [Pi.sub_apply,toggle,ha,binaryEmbed,at_other o j hj,he,hu]

theorem bits (h : Room) (i : Active) (s : Secret l) :
    Slope.bit k (liftBits k h s) i.val =
      (binaryEmbed s (left k l i) : T) * binaryEmbed s (right k l i) := by
  unfold binaryEmbed
  rw [← lift_at k h s (left k l i),← lift_at k h s (right k l i)]
  rfl

theorem gap (hk : 1 ≤ k) (h : Room) (i : Active) (s t : Secret l) (y : Equation k)
    (hs : Roll.accurate k h i.val (clear (lhsBit i) s) y)
    (ht : Roll.accurate k h i.val (raised (lhsBit i) t) y) :
    (mag (dotProduct (direction k (lhsBit i) s t) (part k h y) -
      (D:T)*binaryEmbed t (rhsBit i))).natAbs ≤ tol + tol := by
  rw [Roll.accurate,Slope.target k hk,bits] at hs ht
  have he : raised (lhsBit i) t (rhsBit i) = t (rhsBit i) := by
    simp [raised,toggle,ordered k i,at_other _ _ (ordered k i)]
  have ha : (binaryEmbed (clear (lhsBit i) s) (lhsBit i) : T) = 0 := by
    simp [binaryEmbed,cleared]
  have hb : (binaryEmbed (raised (lhsBit i) t) (lhsBit i) : T) = 1 := by
    simp [binaryEmbed,upper]
  have hc : (binaryEmbed (raised (lhsBit i) t) (rhsBit i) : T) = binaryEmbed t (rhsBit i) := by
    simp only [binaryEmbed,he]
  rw [ha,zero_mul,mul_zero,sub_zero] at hs
  rw [hb,one_mul,hc] at ht
  refine le_trans ?_ ((centeredRepr_sub_natAbs_le _ _).trans (Nat.add_le_add ht hs))
  unfold part
  rw [direction,sub_dotProduct,lift_dot k h _ y.1,lift_dot k h _ y.1]
  simp only [phase,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  exact le_of_eq (congrArg (fun x : T ↦ (mag x).natAbs) (by abel))

end Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual.Interpolation.Motion

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
