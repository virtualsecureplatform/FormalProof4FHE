import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSquareJoint

/-! # Removing the two extra narrow errors by interval flooding -/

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

variable (ρ : Flood)
local notation "wide" => ProbComp.sampleIID (count l) (ρ.sample l)

theorem smooth_twice (s : Secret l) (A : Pad l) (e f : Err) (he : e ∈ support thin)
    (hf : f ∈ support thin) (P : Batch l → Prop) :
    expectation wide (fun u ↦ flag (P (observation s A (e+f+u)))) ≤
    expectation wide (fun u ↦ flag (P (observation s A u))) + (fee ρ l + fee ρ l) := by
  have hh := smooth ρ s A e he (fun Y ↦ P (shift f Y))
  have hu := smooth ρ s A f hf P
  have hx (u : Err) :
      shift f (shift u (observation s A e)) = observation s A (e+f+u) := by
    simp only [shift,observation,Prod.mk.injEq,true_and]
    abel
  have hy (u : Err) : shift f (observation s A u) = shift u (observation s A f) := by
    simp only [shift,observation,Prod.mk.injEq,true_and]
    abel
  simp only [hx,hy] at hh
  rw [← add_assoc]
  exact hh.trans (add_le_add hu le_rfl)

noncomputable def localError (F : TrialRow) (s : Secret l) (A : Pad l) :=
  expectation wide (fun u ↦ flag (¬ Roll.accurate k h i.val s (F (observation s A u))))

noncomputable def mergedError (F : TrialRow) (X Y : Arm) :=
  expectation wide (fun u ↦ flag (fails h L F u X Y))

theorem smooth_block (F : TrialRow) (s t : SideKey) (A B : BlockRows) (e f : Err)
    (he : e ∈ support thin) (hf : f ∈ support thin) :
    mergedError h L ρ F (normal s A e) (normal t B f) ≤
      localError (i := i) h ρ F (join L (s,t)) (Matrix.of (join L (A,B))) +
      (fee ρ l + fee ρ l) := by
  simp only [mergedError,fails,merge_normal]
  exact smooth_twice ρ _ _ _ _ he hf (fun Y ↦ ¬ Roll.accurate k h i.val (join L (s,t)) (F Y))

end Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual.Interpolation.Rectangle

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
