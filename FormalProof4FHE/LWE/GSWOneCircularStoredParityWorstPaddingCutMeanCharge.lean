import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutMeanShortfall

/-! # Only the unconditional probability of accepting a wrong answer remains -/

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
namespace Mini.Remix.Roll.Wet.Public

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

variable (ρ : Flood)
local notation "wide" => ProbComp.sampleIID (count l) (ρ.sample l)
local notation "thin" => ProbComp.sampleIID (count l) (narrow l)


open Tangent (gate)
open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate GSWQuadraticPreimage
local notation "doubleBatch" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Input dimension l
local notation "halves" => splitEquiv R n (count l) (count l)


noncomputable def mistake (h : Room) (j : Edge k) (f : Trial k l) :=
  𝔼 s, rate ρ s (loss k h j f s False)

theorem charge_bound (h : Room) (j : Edge k) (f : Trial k l) {p : ℝ} (a : ℕ)
    (ha : 1 ≤ (a:ℝ)*p) (hp : 2*p ≤ uniformRate f.accept)
    {b : ℕ} (hf : Cheap k f b) {δ : ℝ} (hb : Bound l (addCost.eval k+b) δ) :
    (𝔼 s, charge k ρ h j f p s) ≤ mistake k ρ h j f + ((a:ℝ)*(3*δ) + fee ρ l) := by
  have ht (s : Secret l) : charge k ρ h j f p s ≤
      rate ρ s (loss k h j f s False) + ((a:ℝ)*spread ρ f.accept s + fee ρ l) := by
    apply max_le
    · apply le_add_of_nonneg_right
      have hs : 0 ≤ spread ρ f.accept s := by
        unfold spread expectation
        exact Finset.sum_nonneg (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
      unfold fee Reduction.loss
      positivity
    have he (X : Batch l) : flag (loss k h j f s True X) =
        flag (loss k h j f s False X) + (1 - flag (f.accept X = true)) := by
      cases hx : f.accept X <;> simp [loss,hx,flag]
    have hr : rate ρ s (loss k h j f s True) =
        rate ρ s (loss k h j f s False) + (1 - rate ρ s (fun X ↦ f.accept X = true)) := by
      simp only [rate,he,expectation_add,SquaredBias.expectation_sub,expectation_const,
        Finset.expect_add_distrib,Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty]
    linarith only [hr,shortfall ρ f.accept s a ha hp]
  have hm := Finset.expect_le_expect (s := Finset.univ) (fun s _ ↦ ht s)
  simp only [Finset.expect_add_distrib,← Finset.mul_expect,
    Finset.expect_const Finset.univ_nonempty] at hm
  exact hm.trans (add_le_add le_rfl (add_le_add
    (mul_le_mul_of_nonneg_left (spread_bound k ρ h hf.1 hb) (Nat.cast_nonneg _)) le_rfl))

end Mini.Remix.Roll.Wet.Public

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
