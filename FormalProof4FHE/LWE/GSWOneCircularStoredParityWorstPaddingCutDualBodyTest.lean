import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutDualBodyCheck

/-! # Replacing the dummy with a genuine second body on the same matrix -/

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
namespace Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual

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

noncomputable def genuine (h : Room) (o : Fin n) (F : Plans)
    (s : Secret l) (e : Err) (x : Vec) :=
  𝔼 t, 𝔼 A, expectation wide (fun u ↦ flag (miss k h o F s
    (pair o A (observation s A e).2 (observation (clear o t) A u).2) x))

theorem replace (hk : 1 ≤ k) (h : Room) (o : Fin n) (F : Plans)
    (s : Secret l) (e : Err) (x : Vec) {J : Polynomial ℕ} (hf : Cheap k (F x) (J.eval k))
    {δ : ℝ} (hd : close ρ l ((price J).eval k) δ) :
    (𝔼 A, 𝔼 c, flag (miss k h o F s (pair o A (observation s A e).2 c) x)) ≤
      genuine k ρ h o F s e x + δ := by
  have ht := hd o _ (compile k hk h o s e hf)
  rw [uniform_expand,← Finset.univ_product_univ,Finset.expect_product] at ht
  simp only [Function.comp_apply,check_eq,attach,rate,observation] at ht
  exact ht

noncomputable def risk (h : Room) (o : Fin n) (F : Plans) :=
  𝔼 s, expectation wide (fun e ↦ 𝔼 x, genuine k ρ h o F (clear o s) e x)

theorem transfer (hk : 1 ≤ k) (h : Room) (o : Fin n) (F : Plans)
    {J : Polynomial ℕ} (hf : ∀ x, Cheap k (F x) (J.eval k))
    {δ : ℝ} (hd : close ρ l ((price J).eval k) δ) :
    test ρ o (fun s Y ↦ 𝔼 x, flag (miss k h o F s Y x)) ≤ risk k ρ h o F + δ := by
  unfold test risk
  rw [← Finset.expect_const (ι := Secret l) Finset.univ_nonempty δ,
    ← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro s _
  rw [← expectation_const wide δ,← expectation_add]
  apply Span.mono_E
  intro e
  have ht := Finset.expect_le_expect (s := Finset.univ)
    (fun x _ ↦ replace k ρ hk h o F (clear o s) e x (hf x) hd)
  rw [Finset.expect_comm,Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty] at ht
  refine le_trans ?_ ht
  apply Finset.expect_le_expect
  intro A _
  rw [Finset.expect_comm]

end Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
