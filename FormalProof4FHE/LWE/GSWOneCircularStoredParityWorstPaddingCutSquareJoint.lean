import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSquareReplace

/-! # The two independent LWE comparisons preserve the quarter bound -/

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

theorem fork_shift {G H : (Arm) → ℝ} {δ : ℝ} (he : ∀ X, G X ≤ H X + δ) :
    fork G ≤ fork H + δ := by
  have hh : fork G ≤ fork (fun X ↦ H X + δ) := by
    apply Span.mono_E
    intro x
    apply Span.mono_E
    intro y
    apply Finset.expect_le_expect
    intro A _
    exact Finset.expect_le_expect (fun a _ ↦ he _)
  simpa only [fork,Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,
    expectation_add,expectation_const] using hh

theorem clean_shift {G H : (Arm) → ℝ} {δ : ℝ} (he : ∀ X, G X ≤ H X + δ) :
    clean G ≤ clean H + δ := by
  have hh : clean G ≤ clean (fun X ↦ H X + δ) := by
    apply Finset.expect_le_expect
    intro s _
    apply Span.mono_E
    intro e
    exact Finset.expect_le_expect (fun A _ ↦ he _)
  simpa only [clean,Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,
    expectation_add,expectation_const] using hh

theorem clean_average {α : Type} [Fintype α] (G : α → (Arm) → ℝ) :
    (𝔼 x, clean (G x)) = clean (fun Y ↦ 𝔼 x, G x Y) := by
  simp only [clean,exchange]
  rw [Finset.expect_comm]
  exact Finset.expect_congr rfl (fun _ _ ↦ Finset.expect_comm _ _ _)

theorem clean_expect {α : Type} [Fintype α] (P : ProbComp α) (G : α → (Arm) → ℝ) :
    expectation P (fun x ↦ clean (G x)) = clean (fun Y ↦ expectation P (fun x ↦ G x Y)) := by
  simp only [clean,exchange]
  apply Finset.expect_congr rfl
  intro s _
  exact Finset.expect_congr rfl (fun _ _ ↦ swap _ _ _)

theorem joint (hk : 1 ≤ k) (u : Err) {F : TrialRow} {J : Polynomial ℕ}
    (hf : Fast k F (J.eval k)) {δ : ℝ} (hd : SmallGap l ((price J).eval k) δ) :
    1/4 ≤ clean (fun Y ↦ clean (fun X ↦ flag (fails h L F u X Y))) + δ + δ := by
  have ht := (rectangle h L hk F u).trans
    (fork_shift (fun X ↦ replace hd (right_test h L hk u hf X)))
  have hh (G : (Arm) → (Arm) → ℝ) :
      fork (fun X ↦ clean (G X)) = clean (fun Y ↦ fork (fun X ↦ G X Y)) := by
    unfold fork
    simp only [clean_average,clean_expect]
  rw [hh] at ht
  exact ht.trans (add_le_add (clean_shift (fun Y ↦ replace hd (left_test h L hk u hf Y))) le_rfl)

end Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual.Interpolation.Rectangle

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
