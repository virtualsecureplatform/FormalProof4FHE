import FormalProof4FHE.LWE.GSWOneCircularWalshStreamBlocks

/-! # From the adaptive block bound to original fresh-key security -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.WalshStream

open Prediction
open Parity (combine)
open WalshProduct (signal comparison reserve height portion Ready row row_pay
  family ready exponent product_mean projection_le)

open OracleComp BoundedMoment
open scoped FormalProof4FHE ENNReal

open Filter Finset WalshWindow

/-! ## The number of blocks sufficient for the comparison -/

section

variable {n m w u : ℕ}

theorem decay {b : ℕ} (hw : 0 < w) (hm : 0 < m) (hnb : n ≤ 4*m*b)
    (hbu : denominator w*(2*u) ≤ b) :
    (1-saving w)^b * (1+saving w/(8*m))^n ≤ (1/2:ℝ)^u := by
  have hd := positive hw
  have hs := saving_pos hw
  have hz : 0 ≤ 1-saving w := by linarith [saving_le hw]
  have hl : 1-saving w ≤ Real.exp (-saving w) := by
    linarith [Real.add_one_le_exp (-saving w)]
  have hr : 1+saving w/(8*m) ≤ Real.exp (saving w/(8*m)) := by
    linarith [Real.add_one_le_exp (saving w/(8*m))]
  calc
    _ ≤ Real.exp (-saving w)^b * Real.exp (saving w/(8*m))^n :=
      mul_le_mul (pow_le_pow_left₀ hz hl _) (pow_le_pow_left₀ (by positivity) hr _)
        (by positivity) (by positivity)
    _ ≤ Real.exp (-1)^u := by
      rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,
        ← Real.exp_nat_mul,Real.exp_le_exp]
      have h1 : (n:ℝ) * (saving w/(8*m)) ≤ 4*m*b * (saving w/(8*m)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hnb) (by positivity)
      have h2 : 2*(u:ℝ) ≤ (b:ℝ)*saving w := by
        rw [saving,mul_one_div,le_div_iff₀ (by positivity),mul_comm]
        exact_mod_cast hbu
      rw [show 4*(m:ℝ)*b * (saving w/(8*m)) = (b:ℝ)*saving w/2 by field_simp; ring] at h1
      linarith only [h1,h2]
    _ ≤ _ := by
      apply pow_le_pow_left₀ (by positivity)
      rw [Real.exp_neg,← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])

theorem budget (hw : 0 < w) (hm : 0 < m)
    (hn : m*(denominator w*(2*(u+1))) ≤ n) :
    (1-saving w)^(n/m) * (1+saving w/(8*m))^n ≤ (1/2:ℝ)^u := by
  have hd := positive hw
  have hu : denominator w*(2*(u+1)) ≤ n/m :=
    (Nat.le_div_iff_mul_le hm).mpr ((mul_comm _ _).le.trans hn)
  apply decay hw hm _ (le_trans (by gcongr; omega) hu)
  have he : 1 ≤ n/m := le_trans (Nat.succ_le_of_lt (by positivity)) hu
  refine (Nat.lt_mul_div_succ n hm).le.trans ?_
  rw [show 4*m*(n/m) = m*(4*(n/m)) by ring]
  exact Nat.mul_le_mul_left _ (by omega)

end

/-! ## Averaging over the rows before summing the surviving characters -/

section

variable {n w a h u : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
local notation "K" => Bits n
local notation "Fn" => Bits n → ℝ
local notation "Dual" => AddChar G ℂ
local notation "Rows" => Fin n → G
local notation "Test" => (Fin n → G) → G → Bits n → ℝ

abbrev Stream (w : ℕ) (f : Fn) := Blocks w (window w) f

theorem cap_mean (χ : Dual) (hw : 0 < w) (ho : period w * span w < addOrderOf χ) :
    (𝔼 T : Rows, cap w (window w) (χ ∘ T)) ≤
      (1-saving w)^(n/window w) * (1+saving w/(8*(window w:ℝ)))^n := by
  simp only [cap,Function.comp_apply]
  rw [← Finset.mul_expect,product_mean (fun _ : Fin n ↦ fun x ↦ factor w (window w) (χ x))]
  simp only [Finset.prod_const,card_univ,Fintype.card_fin]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by linarith [saving_le hw]) _)
  exact pow_le_pow_left₀ (Finset.expect_nonneg fun _ _ ↦ factor_nonneg hw _ _)
    (factor_mean χ hw ho) _

theorem mean_bound (χ : Dual) (hw : 0 < w) (ho : period w * span w < addOrderOf χ)
    (hn : window w*(denominator w*(2*(u+1))) ≤ n)
    (J : Rows → K → ℝ) (h : ∀ T, Stream w (J T)) :
    (𝔼 T, ‖signal χ T (J T)‖) ≤ (1/2:ℝ)^u := by
  refine (Finset.expect_le_expect fun T _ ↦ (h T).signal_bound hw (window_pos hw) χ T).trans ?_
  exact (cap_mean χ hw ho).trans (budget hw (window_pos hw) hn)

theorem compare (D : G → G) (hd : NativeCube.Representative h D)
    (hg : ∀ x : G, (2^a : ℕ) • x = 0) (J : Test)
    (hw : 0 < w) (ho : period w * span w ≤ 2^h) (hn : window w*(denominator w*(2*(u+1))) ≤ n)
    (hj : ∀ T z, Stream w (J T z)) :
    |WalshBand.contrast D J| ≤ Fintype.card G * (1/2:ℝ)^u := by
  refine comparison D hd hg _ (by positivity) ?_
  intro χ hχ
  rw [Finset.expect_comm]
  exact Finset.expect_le univ_nonempty fun z _ ↦
    mean_bound χ hw (ho.trans_lt hχ) hn (fun T ↦ J T z) fun T ↦ hj T z

end

/-! ## Security for adaptive blocks at the native projection -/

section

open GSWSelfKey GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters StoredParity.Circuit
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Small Hard)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot smaller)
open GSWStoredSecurityView GSWMixedStoredView
open NativeBias (pay)
open WalshBand (term average pointwise contrast scale_cancel)
open StoredParity.Circuit.Correction.Worst.Padding (dim_formula)

variable (k : ℕ)
local notation "N" => dimension k
local notation "offer" => ViewObserver k
local notation "ScaleOK" => (atRoot k ≤ k)
local notation "Half" => (1/2:ℝ)^k
local notation "im" => HelperEntropy.Image k
local notation "Test" => (Fin (dimension k) → im) → im → Bits (dimension k) → ℝ
local notation "readyAt" => Ready k (reserve k) (portion k) (height k)
local notation "low" => NativeCube.lowBits k (height k)
local notation "u" => NativeAux.bits k + k
local notation "extra" => 64 * (NativeAux.bits k + k + 1) ≤ N/5
variable {w : ℕ}

def Fits (w : ℕ) := 0 < w ∧ period w * span w ≤ 2^height k ∧ window w*(denominator w*(2*((u)+1))) ≤ N

theorem finite (hw : Fits k w) (J : Test) (hj : ∀ T z, Stream w (J T z)) :
    |contrast low J| ≤ Half :=
  (compare _ (NativeCube.representative k _) (exponent k) J
    hw.1 hw.2.1 hw.2.2 hj).trans_eq (scale_cancel k)

theorem threshold (hk : ScaleOK) (hr : readyAt) (hx : extra)
    (hw : Fits k w) (d : offer) (hj : ∀ X, Stream w (row k d X)) :
    |term k hk (family k d)| ≤ (Half + Half) + Half := by
  let D := family k d
  have h (X) : Stream w (pay k D X) := by
    rw [show D = family k d from rfl,row_pay]
    exact (hj X).translate _
  have ht := WalshBand.term_error k hk hr hx D
  have hu : |WalshBand.average k hk D (contrast low)| ≤ Half := by
    have hz : WalshBand.average k hk D (fun _ ↦ 0) = 0 := by
      simp only [WalshBand.average,expectation_const,Finset.expect_const Finset.univ_nonempty]
    conv_lhs => rw [← sub_zero (WalshBand.average _ _ _ _),← hz]
    refine pointwise k hk D _ _ fun c x e ↦ ?_
    rw [sub_zero]
    exact finite k hw _ (fun _ _ ↦ h _)
  rw [abs_sub_comm] at ht
  have he := abs_sub_le (term k hk D) (WalshBand.average k hk D (contrast low)) 0
  rw [sub_zero,sub_zero] at he
  exact he.trans (add_le_add ht hu)

theorem security (hl : Hard dimension) (P : Polynomial ℕ) (d : ∀ i, ViewObserver i)
    (hd : Small d P)
    (h : ∀ᶠ i in atTop, ∃ a, Fits i a ∧ ∀ X, Stream a (row i (d i) X)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (d i))) := by
  have hn := DiscreteGaussianTail.half_pow_negligible
  refine (WalshBand.observer_iff hl P d hd).mpr
    (negligible_of_eventuallyLE ?_ (negligible_ofReal_add (negligible_ofReal_add hn hn) hn))
  filter_upwards [h,ready,smaller,WalshBand.eventually_extra] with i hi hr hk hx
  obtain ⟨a,ha,hf⟩ := hi
  rw [WalshBand.contribution,dite_eq_left hk]
  exact ENNReal.ofReal_le_ofReal (threshold i hk hr hx ha _ hf)

end

end FormalProof4FHE.LWE.GSWOneCircular.WalshStream
