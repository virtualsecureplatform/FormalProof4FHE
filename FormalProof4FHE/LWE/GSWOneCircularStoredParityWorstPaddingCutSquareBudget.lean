import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSquareDetector

/-! # A common binary LWE bound at the block dimension -/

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

open Tangent (gate)
open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate GSWQuadraticPreimage
local notation "InputD" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Input sideDim l
local notation "halvesD" => splitEquiv R (sideDim l) (count l) (count l)

def SmallGap (l b : ℕ) (δ : ℝ) :=
  ∀ f, Builds (batch (modulus l) (sideDim l) (count l) (width l)) {f} b →
    realMean (fun X ↦ flag (f X = true)) ≤ (𝔼 X, flag (f X = true)) + δ

theorem envelope (hl : Hard sideDim) (J : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, (∀ t, 0 ≤ δ t) ∧ negligible (fun t ↦ ENNReal.ofReal (δ t)) ∧
      ∀ t, SmallGap (atRoot t) (J.eval t) (δ t) := by
  let P := J.comp (Polynomial.X^2)
  choose G hg hm using maximum sideDim P
  refine ⟨_,?_,index_negligible (hl P G hg),?_⟩
  · intro t
    rw [cost,advantage_eq_boolDistAdvantage]
    exact abs_nonneg _
  intro t f hf
  have he : J.eval t ≤ P.eval (atRoot t) := by
    unfold P
    rw [Polynomial.eval_comp,Polynomial.eval_pow,Polynomial.eval_X]
    exact poly_mono J (by have := square_bound t; omega)
  have hu := hm (atRoot t) _ (front_gate (hf.budget he))
  rw [← single_gap] at hu
  linarith only [le_of_abs_le hu]

def Feasible (G : (Arm) → ℝ) (b : ℕ) :=
  ∀ (a : Bool) (x : Witness), ∃ f : Sub → Bool, Builds pins {f} b ∧
    ∀ Y, G (inject a x.1 x.2 Y) = flag (f Y = true)

end Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual.Interpolation.Rectangle

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
