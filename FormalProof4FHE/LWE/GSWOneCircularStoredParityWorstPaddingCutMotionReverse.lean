import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutMotionLimit

/-! # Reversing the planted comparison with one additional Boolean gate -/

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
namespace Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual.Interpolation.Motion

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

variable (ρ : Flood)
local notation "wide" => ProbComp.sampleIID (count l) (ρ.sample l)

open Rounded.Adaptive (reroute move)

local notation "Event" => Secret l → (Err) → Secret l → (Err) → Pad l → ℝ

theorem opposite (o : Fin n) {a : ℕ} (f : Batch l → Bool) (hf : Builds raw {f} a)
    {δ : ℝ} (hd : close ρ l (a+1) δ) :
    (𝔼 s, rate ρ (clear o s) (fun Y ↦ f Y = true)) ≤ uniformRate f + δ := by
  have hg := hd o _ (combine hf (Builds.constant raw true) (fun b _ ↦ !b))
  have he (Y) : flag ((!f Y) = true) = 1 - flag (f Y = true) := by
    cases f Y <;> norm_num [flag]
  simp only [uniform_expand,rate,he,SquaredBias.expectation_sub,expectation_const,
    Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty] at hg
  rw [uniform_expand]
  unfold rate
  linarith only [hg]

theorem backwards (hk : 1 ≤ k) (h : Room) (i : Active) (s : Secret l) (e : Err)
    {F : TrialRow} {J : Polynomial ℕ} (hf : Fast k F (J.eval k))
    {δ : ℝ} (hd : close ρ l ((Interpolation.price J).eval k+1) δ) :
    (𝔼 t, expectation wide (fun u ↦ 𝔼 A, branch k h i F s e t u A)) ≤
      (𝔼 A, flag (¬ Roll.accurate k h i.val s (F (observation s A e)))) + δ := by
  let o := left k l i
  have ht := opposite ρ o _ (Interpolation.compile k hk h i s e hf) hd
  rw [uniform_expand,← Finset.univ_product_univ,Finset.expect_product] at ht
  rw [oriented o s e (fun Y ↦ flag (¬ Roll.accurate k h i.val s (F Y)))]
  simp only [rate,detector,Function.comp_apply,probe,attach,observation,decide_eq_true_eq] at ht
  simp only [exchange]
  exact ht

end Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual.Interpolation.Motion

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
