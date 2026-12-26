import FormalProof4FHE.LWE.GSWOneCircularNativeSpanSpectrum

/-! # Counting Walsh frequencies away from the middle layers -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeSpan
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open HelperEntropy

open NativeHints

open NativeAux

variable {n : ℕ}

def support (z : Bits n) := Finset.univ.filter fun i ↦ z i = true

noncomputable def disparity (z : Bits n) : ℝ := ∑ i, if z i then (-1 : ℝ) else 1

theorem disparity_eq (z : Bits n) :
    disparity z = (n : ℝ) - 2 * (support z).card := by
  have he (i : Fin n) : (if z i then (-1 : ℝ) else 1) =
      1 - 2 * (if z i then 1 else 0) := by cases z i <;> norm_num
  unfold disparity
  simp only [he, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, support]

/-- Frequencies strictly inside a symmetric band around half the dimension. -/
noncomputable def band (n r : ℕ) :=
  Finset.univ.filter fun z : Bits n ↦ disparity z ^ 2 < 2 * (n : ℝ) * r

theorem in_band (z : Bits n) (r : ℕ) : z ∈ band n r ↔
    ((n : ℝ) - 2 * (support z).card)^2 < 2 * (n : ℝ) * r := by
  simp [band,disparity_eq]

theorem moment (n : ℕ) (x : ℝ) :
    (∑ z : Bits n, Real.exp (x * disparity z)) = (2 * Real.cosh x)^n := by
  let f (_ : Fin n) (b : Bool) := Real.exp (x * (if b then (-1 : ℝ) else 1))
  have h (i : Fin n) : (∑ b, f i b) = 2 * Real.cosh x := by
    simp only [Fintype.sum_bool, f, Real.cosh_eq, Bool.false_eq_true, ite_false, ite_true,
      mul_one, mul_neg]
    ring
  have he := Fintype.prod_sum (κ := fun _ : Fin n ↦ Bool) f
  rw [← show (∏ i, ∑ b, f i b) = (2 * Real.cosh x)^n by
    simp only [h,Finset.prod_const,Finset.card_univ,Fintype.card_fin],he]
  simp only [disparity,Finset.mul_sum,Real.exp_sum,f]

noncomputable def tilt (x : ℝ) (z : Bits n) :=
  Real.exp (x * disparity z - (n : ℝ) * (x^2 / 2))

theorem tilt_sum (n : ℕ) (x : ℝ) : (∑ z : Bits n, tilt x z) ≤ 2^n := by
  simp only [tilt,Real.exp_sub,← Finset.sum_div,moment,Real.exp_nat_mul,mul_pow]
  rw [div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.cosh_pos _).le
    (Real.cosh_le_exp_half_sq _) _) (by positivity)

theorem exp_le_tilt {r : ℕ} (hn : 0 < n) (z : Bits n)
    (h : 2 * (n : ℝ) * r ≤ disparity z ^ 2) :
    let x := √(2 * (n : ℝ) * r) / n
    Real.exp r ≤ tilt x z + tilt (-x) z := by
  let b := √(2 * (n : ℝ) * r)
  have hb : b^2 = 2 * (n : ℝ) * r := Real.sq_sqrt (by positivity)
  have ha : b ≤ |disparity z| := (Real.sqrt_le_iff.mpr
    ⟨abs_nonneg _,by rwa [sq_abs]⟩)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have he : (b / n) * b - (n : ℝ) * ((b / n)^2 / 2) = r := by
    field_simp
    nlinarith only [hb]
  have ht := mul_le_mul_of_nonneg_left ha (show 0 ≤ b / n by unfold b; positivity)
  unfold tilt
  dsimp only
  rcases le_total 0 (disparity z) with hz|hz
  · refine le_add_of_le_of_nonneg (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
    rw [abs_of_nonneg hz] at ht
    change (r : ℝ) ≤ b / n * _ - _
    linarith only [he,ht]
  · refine le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.mpr ?_)
    rw [abs_of_nonpos hz] at ht
    change (r : ℝ) ≤ -(b / n) * _ - (n : ℝ) * ((-(b / n))^2 / 2)
    linarith only [he,ht]

theorem band_count (n r : ℕ) (hn : 0 < n) :
    ((band n r)ᶜ).card * 2 ^ r ≤ 2 * 2 ^ n := by
  let x := √(2 * (n : ℝ) * r) / n
  have he : (2:ℝ)^r ≤ Real.exp r := by
    rw [← mul_one (r:ℝ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
  have h : (((band n r)ᶜ).card : ℝ) * 2^r ≤ 2 * 2^n := by
    rw [← nsmul_eq_mul,← Finset.sum_const,two_mul]
    refine le_trans ?_ (add_le_add (tilt_sum n x) (tilt_sum n (-x)))
    rw [← Finset.sum_add_distrib]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ (band n r)ᶜ) (fun _ _ _ ↦ add_nonneg
        (Real.exp_pos _).le (Real.exp_pos _).le))
    apply Finset.sum_le_sum
    intro z hz
    refine he.trans (exp_le_tilt hn z ?_)
    simpa [band] using hz
  exact_mod_cast h

open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Mini.Remix (atRoot smaller)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "im" => HelperEntropy.Image k
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "offer" => ViewObserver k

local notation "cardS" => (Fintype.card (Bits (dimension k)) : ℝ)
local notation "cardI" => (Fintype.card (HelperEntropy.Image k) : ℝ)
local notation "Kernel" => Bits (dimension k) → Bits (dimension k) → ℝ

open Switch.Slice (coefficient)
local notation "Sets" => Bits (dimension k) → Finset (Bits (dimension k))

noncomputable def middle := band N (reserve k)

theorem outside_budget : ((middle k)ᶜ).card ≤ NativeHints.budget k := by
  have hn : 0 < N := by rw [dim_formula]; positivity
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^(reserve k) by positivity)
  refine (band_count N _ hn).trans ?_
  rw [NativeHints.budget,← pow_add, mul_comm 2,← pow_succ]
  apply Nat.pow_le_pow_right (by decide)
  unfold remaining reserve
  omega

theorem iff_middle (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (d i))) ↔
    negligible (fun i ↦ ENNReal.ofReal (contribution i (d i) fun _ ↦ middle i)) := by
  apply iff_contribution hl P d hd (fun i _ ↦ middle i)
  filter_upwards with i
  rw [Finset.expect_const Finset.univ_nonempty]
  exact Nat.cast_le.mpr (outside_budget i)

theorem outside_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P)
    (h : ∀ᶠ i in atTop, ∀ X z, z ∈ middle i → coefficient (response i (d i) X) z = 0) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (d i))) := by
  apply spectrum_secure hl P d hd
  filter_upwards [h] with i hi
  exact ⟨(middle i)ᶜ,outside_budget i,fun X z hz ↦ hi X z (by simpa using hz)⟩

theorem circular_iff_middle (hl : Hard dimension) :
    Circular ↔ ∀ (P : Polynomial ℕ) (d : ∀ i, ViewObserver i), Small d P →
      negligible (fun i ↦ ENNReal.ofReal (contribution i (d i) fun _ ↦ middle i)) :=
  ⟨fun h P d hd ↦ (iff_middle hl P d hd).mp (h P d hd),
   fun h P d hd ↦ (iff_middle hl P d hd).mpr (h P d hd)⟩

theorem relative_width (a : ℕ) : ∀ᶠ i in atTop, ∀ z ∈ middle i,
    (a : ℝ) * |(dimension i : ℝ) - 2 * (support z).card| < dimension i := by
  filter_upwards [projection_space (a^2)] with i hi
  intro z hz
  have hn : 0 < dimension i := by rw [dim_formula]; positivity
  have h := (in_band z (reserve i)).mp hz
  have ha : (a:ℝ)^2 * (2 * (dimension i : ℝ) * reserve i) ≤ (dimension i : ℝ)^2 := by
    have hs : 2 * (a^2 * reserve i) ≤ dimension i := by
      rw [dim_formula]
      refine Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul_left _ ?_) hi)
      unfold reserve
      omega
    exact_mod_cast (show a^2 * (2 * dimension i * reserve i) ≤ dimension i^2 by
      nlinarith only [Nat.mul_le_mul_left (dimension i) hs])
  by_cases ha0 : a = 0
  · rw [ha0,Nat.cast_zero,zero_mul]
    exact Nat.cast_pos.mpr hn
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [mul_pow,sq_abs]
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left h (by positivity)) ha

end FormalProof4FHE.LWE.GSWOneCircular.NativeSpan
