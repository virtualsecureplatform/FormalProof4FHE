import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSquareFour

/-! # A single block test from ordinary binary LWE -/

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

def bitTest (f : Sub → Bool) := fun X ↦ (pure (f X) : ProbComp Bool)

def front (f : Sub → Bool) (X : InputD) := f (halvesD X).1

theorem front_gate {f : Sub → Bool} {b : ℕ} (hf : Builds pins {f} b) :
    Builds (inputs sideDim l) {front f} b := by
  have hl : Builds (inputs sideDim l) (pull (fun X ↦ (halvesD X).1) pins) 0 := by
    apply Builds.wires
    rintro _ ⟨_,⟨⟨r',j,m⟩,rfl⟩,rfl⟩
    exact ⟨(r',Fin.castAdd (count l) j,m),by cases r' <;> rfl⟩
  have ha := hl.series (hf.subst (fun X ↦ (halvesD X).1))
  simp only [pull,Set.image_singleton,zero_add] at ha
  exact ha

theorem score_flag (P : ProbComp Sub) (f : Sub → Bool) :
    Extrapolate.score P (bitTest f) = expectation P (fun X ↦ flag (f X = true)) := by
  rw [Extrapolate.score,PartialSearch.event]
  apply congrArg (expectation _)
  funext X
  cases hx : f X <;> simp [bitTest,hx,flag]

theorem single_gap (f : Sub → Bool) :
    |realMean (fun X ↦ flag (f X = true)) - (𝔼 X, flag (f X = true))| =
      cost sideDim l (front f) := by
  let g := fun _ : Sub ↦ true
  have he : Tangent.Twin.run (Tangent.Clique.Direct.Reorder.Block.Fixed.both (bitTest f) (bitTest g)) =
      fun X ↦ (pure (front f X) : ProbComp Bool) := by
    funext X
    simp [Tangent.Twin.run,Function.uncurry,Tangent.Clique.Direct.Reorder.Block.Fixed.both,gate,bitTest,front,g]
    cases f (halvesD X).1 <;> rfl
  have ht (P : ProbComp Sub) : Extrapolate.score P (bitTest g) = 1 := by
    simp [score_flag,g,flag,expectation_const]
  have hh := cross (narrow l) (bitTest f) (bitTest g)
  rw [he] at hh
  simp only [ht,mul_one,score_flag,Tangent.Twin.fixed,Span.bind_E,expectation_pure,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card] at hh
  rw [cost,advantage_eq_boolDistAdvantage,realMean,witness_mean]
  simp only [exchange,small]
  exact congrArg (fun x : ℝ ↦ |x|) hh.symm

end Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual.Interpolation.Rectangle

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
