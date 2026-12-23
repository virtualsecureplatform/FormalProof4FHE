import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSharingScalar

/-! # An average error bound from one orientation -/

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
namespace Mini.Remix.Roll.Wet.Public.Slope.Sharing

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
open Rounded.Adaptive (left right)

noncomputable def loss (ρ : Flood) (h : Room) (o : Fin n) (F : Plans)
    (s : Secret l) (A : Pad l) :=
  expectation (ProbComp.sampleIID (count l) (ρ.sample l))
    (fun u ↦ 𝔼 x, flag (wrong k h o F s (observation s A u) x))

noncomputable def risk (ρ : Flood) (h : Room) (o : Fin n) (F : Plans) :=
  𝔼 s, 𝔼 A, loss k ρ h o F s A

theorem risk_le (ρ : Flood) (h : Room) (i : Active) (F : Plans) :
    (𝔼 B, riskAt k ρ h i.val (family k h i F B) (base k i B)) ≤
      risk k ρ h (left k l i) F + risk k ρ h (left k l i) F := by
  let o := left k l i
  have he : risk k ρ h o F =
      𝔼 s, 𝔼 A, loss k ρ h o F (toggle o s) (flipRow o A) :=
    (Fintype.expect_equiv (toggle o) _ _ (fun s ↦
      Fintype.expect_equiv (flipRow o) _ _ (fun A ↦ rfl))).symm
  conv => rhs; rhs; rw [he]
  unfold riskAt risk
  rw [Finset.expect_comm,← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro s _
  rw [Finset.expect_comm,← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro A _
  rw [← exchange,loss,loss,← expectation_add]
  apply Span.mono_E
  intro u
  let Y := observation s A u
  let G := fun x ↦ flag (wrong k h o F s Y x) +
    flag (wrong k h o F (toggle o s) (mirror o Y) x)
  rw [← Finset.expect_add_distrib,← mirror_law]
  change _ ≤ 𝔼 x, G x
  rw [← average_line k i G]
  apply Finset.expect_le_expect
  intro B _
  apply Finset.expect_le_expect
  intro a _
  simp only [failed,fault,accepts,answers,fits,base, family,← change_one]
  have ht := bad k h o F s Y (line k i B a)
  unfold G flag
  split_ifs <;> first | norm_num1; done | solve_by_elim | grind

end Mini.Remix.Roll.Wet.Public.Slope.Sharing

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
