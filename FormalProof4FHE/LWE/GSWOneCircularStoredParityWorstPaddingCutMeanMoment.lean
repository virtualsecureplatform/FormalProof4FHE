import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutMeanCross

/-! # Acceptance fluctuations across secrets from two Boolean tests -/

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


def Bound (l b : ℕ) (δ : ℝ) :=
  ∀ t : Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Input dimension l → Bool, Builds (inputs dimension l) {t} (b+b+1) → cost dimension l t ≤ δ

theorem unitScore (P : ProbComp (Batch l)) :
    Extrapolate.score P (testBit (fun _ ↦ true)) = 1 := by
  rw [Extrapolate.score,PartialSearch.event]
  simp [testBit,expectation_const]

theorem moment {f : Batch l → Bool} {b : ℕ} (hf : Builds raw {f} b)
    {δ : ℝ} (hb : Bound l b δ) :
    (𝔼 s, (fixedRate f s - uniformRate f)^2) ≤ 3*δ := by
  have h₁ := hb _ (compiled hf ((Builds.constant raw true).budget (Nat.zero_le b)))
  have h₂ := hb _ (compiled hf hf)
  rw [← cross_cost] at h₁ h₂
  have ht (s : Secret l) : fixedRate (fun _ ↦ true) s = 1 := unitScore _
  have hu : uniformRate (l := l) (fun _ ↦ true) = 1 := unitScore _
  simp only [ht,hu,mul_one] at h₁
  have ha : uniformRate f ≤ 1 := by
    simpa only [uniformRate,Extrapolate.score,ENNReal.toReal_one] using
      ENNReal.toReal_mono ENNReal.one_ne_top
        (show Pr[= true | ($ᵗ Batch l) >>= testBit f] ≤ 1 from probOutput_le_one)
  have hn : 0 ≤ uniformRate f := ENNReal.toReal_nonneg
  have hx := mul_le_mul_of_nonneg_right (abs_le.mp h₁).1 hn
  have hy := mul_le_mul_of_nonneg_left ha ((abs_nonneg _).trans h₁)
  simp only [sub_sq]
  simp only [Finset.expect_add_distrib,Finset.expect_sub_distrib,
    Finset.expect_const Finset.univ_nonempty,← Finset.expect_mul,← Finset.mul_expect,sq]
  linarith only [le_of_abs_le h₂,hx,hy]

end Mini.Remix.Roll.Wet.Public

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
