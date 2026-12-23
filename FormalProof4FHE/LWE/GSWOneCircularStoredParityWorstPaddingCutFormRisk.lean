import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutFormTranslate

/-! # Averaging the coefficientwise error over the other quadratic terms -/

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
namespace Mini.Remix.Roll.Wet.Public.Slope.Form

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


open Gates
local notation "Active" => {j : Edge k // live k l j}
local notation "Weights" => {j : Edge k // live k l j} → T
local notation "Trials" => ({j : Edge k // live k l j} → T) → Trial k l

def wrong (h : Room) (F : Trials) (C : Offset) (s : Secret l) (Y : Batch l) (B : Weights) :=
  (F B).accept Y = true ∧ ¬ (mag (phase k (liftBits k h s) ((F B).answer Y) -
    (C s Y + eval k h s B))).natAbs ≤ rootFactor k

noncomputable def risk (ρ : Flood) (h : Room) (F : Trials) (C : Offset) :=
  𝔼 s, 𝔼 A, expectation (ProbComp.sampleIID (count l) (ρ.sample l))
    (fun u ↦ 𝔼 B, flag (wrong k h F C s (observation s A u) B))

noncomputable def base (h : Room) (C : Offset) (B : Weights) (s : Secret l) (Y : Batch l) :=
  C s Y + eval k h s B

theorem fault_eq (h : Room) (F : Trials) (C : Offset) (s : Secret l) (Y : Batch l)
    (i : Active) (B : Weights) (a : T) :
    failed k h i.val (F ∘ line k i B) (base k h C B) s Y a =
      wrong k h F C s Y (line k i B a) := by
  simp only [failed,fault,accepts,answers,Function.comp_apply,fits,base,wrong,change_one,add_assoc]

theorem risk_eq (ρ : Flood) (h : Room) (i : Active) (F : Trials) (C : Offset) :
    (𝔼 B, riskAt k ρ h i.val (F ∘ line k i B) (base k h C B)) = risk k ρ h F C := by
  unfold riskAt risk
  rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro s _
  rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro A _
  rw [← exchange]
  apply congrArg (expectation _)
  funext u
  simp only [fault_eq]
  exact average_line k i (fun B ↦ flag (wrong k h F C s (observation s A u) B))

end Mini.Remix.Roll.Wet.Public.Slope.Form

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
