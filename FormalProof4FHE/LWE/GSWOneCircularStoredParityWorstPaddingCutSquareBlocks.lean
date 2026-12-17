import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSquareLayout

/-! # A marked block has two independent LWE openings -/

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
variable {k : ℕ} {i : {j : Edge k // live k l j}}

def cons {α : Type} (z : α) (x : Fin d → α) : Side → α
  | none => z
  | some j => x j

def splitSide {α : Type} : (α × (Fin d → α)) ≃ (Side → α) where
  toFun p := cons p.1 p.2
  invFun x := (x none,fun j ↦ x (some j))
  left_inv _ := rfl
  right_inv x := by funext j; cases j <;> rfl

def signal (s : SideKey) (A : BlockRows) : Err :=
  fun j ↦ ∑ p, (if s p then (1:R) else 0) * A p j

def small (A : SubRows) (s : SubKey) (e : Err) : Err := binaryEmbed s ᵥ* A + e

def packet (A : SubRows) (b c : Err) : Packet := (cons (b-c) A,b)

def inject (a : Bool) (s : SubKey) (e : Err) (Y : Sub) : Arm :=
  let b := small Y.1 s e
  (cons a s,if a then packet Y.1 Y.2 b else packet Y.1 b Y.2)

def normal (s : SideKey) (A : BlockRows) (e : Err) : Arm :=
  (s,A,signal s A + e)

def merge (L : Layout k i) (u : Err) (X Y : Arm) : Batch l :=
  (Matrix.of (join L (X.2.1,Y.2.1)),X.2.2 + Y.2.2 + u)

def key (L : Layout k i) (X Y : Arm) : Secret l := join L (X.1,Y.1)

theorem signal_cons (a : Bool) (s : SubKey) (A : SubRows) (z e : Err) :
    signal (cons a s) (cons z A) + e = small A s e + (if a then z else 0) := by
  funext j
  simp only [signal,Pi.add_apply,Fintype.sum_option,small,vecMul,dotProduct]
  cases a <;> simp only [cons,binaryEmbed,Bool.false_eq_true,↓reduceIte,Pi.zero_apply,zero_mul,one_mul] <;> abel <;> simp only [add_comm (e j)] <;> rfl

theorem merge_normal (L : Layout k i) (s t : SideKey) (A B : BlockRows) (e f u : Err) :
    merge L u (normal s A e) (normal t B f) =
      observation (join L (s,t)) (Matrix.of (join L (A,B))) (e+f+u) := by
  refine Prod.ext rfl ?_
  funext j
  simp only [merge,normal,observation,Pi.add_apply,vecMul,dotProduct,Matrix.of_apply]
  rw [← L.place.sum_comp,Fintype.sum_sum_type]
  simp only [joined,Sum.elim_inl,Sum.elim_inr,signal,binaryEmbed]
  abel

end Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual.Interpolation.Rectangle

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
