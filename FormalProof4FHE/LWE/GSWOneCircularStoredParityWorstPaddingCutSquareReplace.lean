import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSquareBudget

/-! # Replacing either marked block by an ordinary block -/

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

theorem replace {b : ℕ} {δ : ℝ} (hd : SmallGap l b δ) {G : (Arm) → ℝ}
    (hg : Feasible G b) : fork G ≤ clean G + δ := by
  rw [fork_eq,clean_eq,← Finset.expect_const (ι := Bool) Finset.univ_nonempty δ,
    ← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro a _
  rw [← expectation_const (witness l) δ,← expectation_add]
  apply Span.mono_E
  intro x
  obtain ⟨f,hf,he⟩ := hg a x
  rw [show G ∘ inject a x.1 x.2 = fun Y ↦ flag (f Y = true) from funext he]
  simp only [he]
  exact hd f hf

theorem left_test (hk : 1 ≤ k) (u : Err) {F : TrialRow} {J : Polynomial ℕ}
    (hf : Fast k F (J.eval k)) (Y : Arm) :
    Feasible (fun X ↦ flag (fails h L F u X Y)) ((price J).eval k) := by
  intro a x
  let s := join L (cons a x.1,Y.1)
  refine ⟨_,compile h L hk u hf (inject_gate a x.1 x.2) (fixed Y) s,?_⟩
  intro X
  rw [probe,decide_eq_true_eq]
  rfl

theorem right_test (hk : 1 ≤ k) (u : Err) {F : TrialRow} {J : Polynomial ℕ}
    (hf : Fast k F (J.eval k)) (X : Arm) :
    Feasible (fun Y ↦ flag (fails h L F u X Y)) ((price J).eval k) := by
  intro a x
  let s := join L (X.1,cons a x.1)
  refine ⟨_,compile h L hk u hf (fixed X) (inject_gate a x.1 x.2) s,?_⟩
  intro Y
  rw [probe,decide_eq_true_eq]
  rfl

end Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual.Interpolation.Rectangle

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
