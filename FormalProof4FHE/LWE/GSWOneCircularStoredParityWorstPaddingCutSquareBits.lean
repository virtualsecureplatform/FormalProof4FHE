import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSquareBlocks

/-! # The mixed difference of a common affine output vanishes -/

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

variable {k : ℕ}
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
namespace Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual.Interpolation.Rectangle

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

local notation "d" => sideDim l
local notation "Side" => Option (Fin (sideDim l))
local notation "Place" => Option (Fin (sideDim l)) ⊕ Option (Fin (sideDim l))
local notation "SideKey" => Option (Fin (sideDim l)) → Bool
local notation "SubKey" => Fin (sideDim l) → Bool
local notation "BlockRows" => Option (Fin (sideDim l)) → Fin (count l) → R
local notation "SubRows" => Matrix (Fin (sideDim l)) (Fin (count l)) R
local notation "Packet" => (BlockRows) × (Err)
local notation "Sub" => BatchTranscript R (sideDim l) (count l)
local notation "pins" => batch (modulus l) (sideDim l) (count l) (width l)
local notation "thin" => ProbComp.sampleIID (count l) (narrow l)

local notation "Arm" => (SideKey) × (Packet)
local notation "Witness" => (SubKey) × (Err)
variable {i : {j : Edge k // live k l j}}

variable (h : LayoutFit k l (publicSamples k)) (L : Layout k i)

def arm (A : SubRows) (x y : Witness) (a : Bool) : Arm :=
  (cons a (if a then y.1 else x.1),packet A (small A x.1 x.2) (small A y.1 y.2))

theorem arm_bit (A : SubRows) (x y : Witness) (a : Bool) :
    (arm A x y a).1 none = a := rfl

include h in
theorem product (X Y : Arm) :
    Slope.bit k (liftBits k h (key L X Y)) i.val =
      ((if X.1 none then 1 else 0):T)*((if Y.1 none then 1 else 0):T) := by
  rw [Motion.bits,← L.first,← L.second]
  simp only [binaryEmbed,key,joined,Sum.elim_inl,Sum.elim_inr]

theorem balance (X X' Y Y' : Arm) :
    (binaryEmbed (key L X Y) : Fin n → T) + binaryEmbed (key L X' Y') =
      binaryEmbed (key L X Y') + binaryEmbed (key L X' Y) := by
  funext j
  obtain ⟨a,rfl⟩ := L.place.surjective j
  cases a <;> simp [binaryEmbed,key,joined,add_comm]

include h in
theorem phase_sum (X X' Y Y' : Arm) (z : Equation k) :
    phase k (liftBits k h (key L X Y)) z + phase k (liftBits k h (key L X' Y')) z =
      phase k (liftBits k h (key L X Y')) z + phase k (liftBits k h (key L X' Y)) z := by
  have ht := congrArg (fun x ↦ dotProduct x (part k h z)) (balance L X X' Y Y')
  unfold part at ht
  rw [add_dotProduct,add_dotProduct,lift_dot k h _ z.1,lift_dot k h _ z.1,
    lift_dot k h _ z.1,lift_dot k h _ z.1] at ht
  simp only [phase,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  linear_combination -ht

end Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual.Interpolation.Rectangle

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
