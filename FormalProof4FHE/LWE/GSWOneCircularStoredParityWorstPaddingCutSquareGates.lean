import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSquareSingle

/-! # Generating the auxiliary row and body from a block LWE challenge -/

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

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
local notation "bits" => width l

def blockCost {α : Type} [CommSemiring α] (m z : α) :=
  bodyCost m z + Cell.diffCost z (bodyCost m z) (bodyCost m z)

def ready (X : Sub → (Arm)) :=
  (∀ p j, Has pins bits (fun Y ↦ (X Y).2.1 p j) (blockCost d bits)) ∧
  (∀ j, Has pins bits (fun Y ↦ (X Y).2.2 j) (blockCost d bits))

theorem fixed (x : Arm) : ready (fun _ ↦ x) := by
  constructor
  · intro p j
    exact (Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.constant
      (x.2.1 p j)).budget (Nat.zero_le _)
  intro j
  exact (Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.constant
    (x.2.2 j)).budget (Nat.zero_le _)

theorem packet_gate {b c : Sub → (Err)}
    (hb : ∀ j, Has pins bits (fun Y ↦ b Y j) (bodyCost d bits))
    (hc : ∀ j, Has pins bits (fun Y ↦ c Y j) (bodyCost d bits))
    (s : SideKey) : ready (fun Y ↦ (s,packet Y.1 (b Y) (c Y))) := by
  have eq : modulus l = 2^bits := by unfold modulus width; rfl
  have hx : BatchSize pins bits (fun X : Sub ↦ X) 0 :=
    Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.input
  constructor
  · intro p j
    cases p with
    | some v => exact (hx.1 v j).budget (Nat.zero_le _)
    | none =>
      have ht := plus eq (hb j) (negate eq (hc j))
      simp only [packet,cons,sub_eq_add_neg]
      exact ht.budget (Nat.le_add_left _ _)
  intro j
  exact (hb j).budget (Nat.le_add_right _ _)

theorem inject_gate (a : Bool) (s : SubKey) (e : Err) : ready (inject a s e) := by
  have eq : modulus l = 2^bits := by unfold modulus width; rfl
  have hx : BatchSize pins bits (fun X : Sub ↦ X) 0 :=
    Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.input
  have hb (j) : Has pins bits (fun Y : Sub ↦ small Y.1 s e j) (bodyCost d bits) :=
    plus eq (dot_gate eq s (fun Y : Sub ↦ fun p ↦ Y.1 p j) (fun p ↦ hx.1 p j))
      (constant (e j))
  have hc (j) := (hx.2 j).budget (Nat.zero_le (bodyCost d bits))
  cases a
  · exact packet_gate (b := fun Y ↦ small Y.1 s e) (c := Prod.snd) hb hc _
  exact packet_gate (c := fun Y ↦ small Y.1 s e) (b := Prod.snd) hc hb _

end Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual.Interpolation.Rectangle

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
