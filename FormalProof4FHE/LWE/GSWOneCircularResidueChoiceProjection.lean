import FormalProof4FHE.LWE.GSWOneCircularResidueChoiceCosts

/-! # Only the low residues of each lower mask and response are needed -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ResidueChoice
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeTriangle (DimFamily place)
open Recycle (rows encode)
open RoundTriangle (Report maskWidth tail)
open Sketch (accept)
open VectorOnly (useRange)
open RoundCarry (first carry view)

open NativeBias (uniform_average)
open GSWQuadraticPreimageGSW
open RepeatedTests (both joint)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open UpperChoice (Coins draw bottom bias error price fee)
open SparseFlip (fair_rotation)
open UpperScore (Compatible charge)

section

variable (m : DimFamily) (k : ℕ)
local notation "r" => scale k + atRoot k
local notation "e" => tail k
local notation "v" => 2^(scale k + atRoot k)
local notation "p" => 2^(maskWidth k)

local notation "z" => 2^(tail k)

local notation "Pair" => RoundCarry.Input m k
local notation "inner" => 2^(tail k + (scale k + atRoot k))
local notation "keys" => Bits (m.len k)
local notation "suffix" => Fin (Nat.choose (m.len k) 2) → ZMod (2^(tail k))
local notation "packAt" => RoundCarry.encodeView m k
local notation "eta" => RoundTriangle.cost m k
local notation "lower" => Recycle.Table (Recycle.Vec (2^(tail k + (scale k + atRoot k))) (m.len k))
  (Nat.choose (m.len k) 2)

local notation "YMask" Y:arg => rows.symm ((Y).1.1)
local notation "smallv" => 2^(scale k + atRoot k - tail k)

def Same (X Y : Pair) : Prop :=
  (∀ i j, ((X.1.1 i j).val : ZMod v) = ((Y.1.1 i j).val : ZMod v)) ∧
  ∀ c, ((X.1.2 c).val : ZMod smallv) = ((Y.1.2 c).val : ZMod smallv)

theorem split : v = z*smallv := by
  have ht : e ≤ r := by
    rw [RoundTriangle.twice]
    omega
  rw [← pow_add,Nat.add_sub_of_le ht]

theorem descended {X Y : Pair} (h : Same m k X Y) (t : suffix) :
    NativeTriangle.down v (RoundTriangle.fill t (packAt X)) =
      NativeTriangle.down v (RoundTriangle.fill t (packAt Y)) := by
  have hp : p = v*inner := (RoundCarry.mask_split k).trans (Nat.mul_comm _ _)
  have hs := UpperChoice.stored hp (pow_add 2 e r) (RoundCarry.body_split k) t
  rw [RoundCarry.encodeView,hs X.1 X.2,hs Y.1 Y.2]
  refine Prod.ext (Matrix.ext fun i j ↦ h.1 i j) ?_
  funext c
  exact congrArg ((↑(t c).val : ZMod v) + ·) (by
    rw [← NativeTriangle.high_nat (split k),← NativeTriangle.high_nat (split k),h.2 c])

theorem preserved {X Y : Pair} (h : Same m k X Y) :
    price m k X = price m k Y := by
  refine Finset.expect_congr rfl (fun t _ ↦ ?_)
  unfold TableSeed.fairCost
  rw [descended m k h]

theorem digits (X : lower) :
    TableSeed.digits v (place p X (fun _ _ ↦ (0 : ZMod v))) = TableSeed.digits v X := by
  have hp : p = v*inner := (RoundCarry.mask_split k).trans (Nat.mul_comm _ _)
  funext i j
  change ((((X i j).val : ZMod p) + ((inner*(0 : ZMod v).val : ℕ) : ZMod p)).val : ZMod v) = _
  simp only [ZMod.val_zero,mul_zero,Nat.cast_zero,add_zero,
    ← NativeTriangle.low_apply hp,map_natCast]
  rfl

theorem preserved_real {X Y : Pair} (h : Same m k X Y) :
    charge m k (YMask X) = charge m k (YMask Y) := by
  have ha : TableSeed.digits v (YMask X) = TableSeed.digits v (YMask Y) :=
    funext fun i ↦ funext fun j ↦ h.1 j i
  unfold UpperScore.charge TableSeed.realCost
  rw [digits,digits,ha]

theorem bounds {Z : Pair → Pair} (h : ∀ X, Same m k (Z X) X) :
    fairCost m k Z ≤ fee m k ∧ realCost m k Z ≤ eta := by
  constructor
  · exact (Finset.expect_le_expect fun X _ ↦ (preserved m k (h X)).le).trans
      (UpperChoice.upper_bound m k)
  unfold realCost
  simp_rw [fun Y ↦ preserved_real m k (h Y)]
  have ht (s : keys) (r₀ : Coins m k) : YMask (draw m k s r₀) = r₀.1 :=
    Equiv.symm_apply_apply rows _
  simp only [ht,Finset.expect_const Finset.univ_nonempty]
  rw [NativePad.avg_prod]
  simp only [Finset.expect_const Finset.univ_nonempty]
  exact UpperScore.average_charge m k

end

end FormalProof4FHE.LWE.GSWOneCircular.ResidueChoice
