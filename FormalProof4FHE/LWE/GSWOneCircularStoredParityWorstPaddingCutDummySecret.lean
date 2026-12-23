import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutDummyLaw

/-! # Clearing the designated secret bit with exact probability accounting -/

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
namespace Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy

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

def clear (o : Fin n) (s : Secret l) : Secret l :=
  if s o then toggle o s else s

theorem cleared (o : Fin n) (s : Secret l) : clear o s o = false := by
  cases hs : s o <;> simp [clear,toggle,hs]

theorem halve (o : Fin n) (G : Secret l → ℝ) (hg : ∀ s, s o = true → G s = 0) :
    (𝔼 s, G s) + (𝔼 s, G s) = 𝔼 s, G (clear o s) := by
  have he : (𝔼 s, G (toggle o s)) = 𝔼 s, G s :=
    Fintype.expect_equiv (toggle o) _ _ (fun _ ↦ rfl)
  conv => lhs; rhs; rw [← he]
  rw [← Finset.expect_add_distrib]
  apply Finset.expect_congr rfl
  intro s _
  cases hs : s o
  · rw [hg (toggle o s) (by simp [toggle,hs]),add_zero,clear,hs]
    rfl
  · rw [hg s hs,zero_add,clear,hs]
    rfl

noncomputable def test (ρ : Flood) (o : Fin n) (G : Secret l → Batch l → ℝ) :=
  𝔼 s : Secret l, expectation (ProbComp.sampleIID (count l) (ρ.sample l))
    (fun e ↦ 𝔼 A, 𝔼 c, G (clear o s) (pair o A (observation (clear o s) A e).2 c))

theorem double (ρ : Flood) (h : Room) (o : Fin n) (F : Plans) :
    risk k ρ h o F + risk k ρ h o F =
      test ρ o (fun s Y ↦ 𝔼 x, flag (wrong k h o F s Y x)) := by
  unfold risk
  rw [halve o]
  · apply Finset.expect_congr rfl
    intro s _
    unfold loss
    rw [← exchange]
    apply congrArg (expectation _)
    funext e
    exact real o _ (cleared o s) e (fun Y ↦ 𝔼 x, flag (wrong k h o F (clear o s) Y x))
  intro s hs
  simp [loss,wrong,hs,flag,expectation_const]

end Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
