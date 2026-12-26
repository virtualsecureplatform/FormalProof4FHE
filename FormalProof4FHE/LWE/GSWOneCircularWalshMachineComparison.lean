import FormalProof4FHE.LWE.GSWOneCircularWalshMachinePrograms

/-! # From the state-count estimate to the original GSW comparison -/

open scoped BigOperators Classical ComplexConjugate
namespace FormalProof4FHE.LWE.GSWOneCircular.WalshMachine

open Prediction
open Parity (combine)
open WalshProduct

open OracleComp BoundedMoment
open scoped FormalProof4FHE ENNReal
open Filter
open LeftoverHash (binarySubsetSum)
open Finset

/-! ## Decay of the average product with the number of bits -/

section

variable {n w j t : ℕ} {S : Type} [Fintype S] {G : Type} [AddCommGroup G] [Fintype G]

theorem decay {a b : ℕ} (ha : 0 < a) (hh : a*b ≤ n) :
    (1-1/(a:ℝ))^n ≤ (1/2:ℝ)^b := by
  have hp : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hx : 0 ≤ 1-1/(a:ℝ) := sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) hp
    |>.trans_eq (by norm_num))
  have hy : 1-1/(a:ℝ) ≤ Real.exp (-(1/a)) := by linarith [Real.add_one_le_exp (-(1/(a:ℝ)))]
  calc
    _ ≤ (Real.exp (-(1/a)))^n := pow_le_pow_left₀ hx hy _
    _ ≤ Real.exp (-1)^b := by
      rw [← Real.exp_nat_mul,← Real.exp_nat_mul,Real.exp_le_exp]
      have h : (b:ℝ) ≤ n / a := (le_div_iff₀ (by positivity)).mpr
        (by rw [mul_comm]; exact_mod_cast hh)
      rw [mul_neg,mul_one_div]
      linarith
    _ ≤ _ := by
      apply pow_le_pow_left₀ (by positivity)
      rw [Real.exp_neg,← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])

theorem budget {u : ℕ} (hw : 0 < w) (h : 256*w^4*(w+2*u) ≤ n) :
    w * (1 - 1/(256*(w:ℝ)^4))^n ≤ ((1/2:ℝ)^u)^2 := by
  have hx : (w:ℝ) ≤ 2^w := by exact_mod_cast (Nat.lt_two_pow_self).le
  have he := decay (by positivity : 0 < 256*w^4) h
  push_cast at he
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (w:ℝ))).trans ?_
  refine (mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ (1/2:ℝ)^(w+2*u))).trans_eq ?_
  rw [pow_add,← mul_assoc,← mul_pow,mul_comm 2 u,pow_mul]
  norm_num

end

/-! ## The subset-sum comparison for randomized permutation programs -/

section

variable {n w j t : ℕ} {S : Type} [Fintype S] {G : Type} [AddCommGroup G] [Fintype G]
local notation "K" => Bits n
local notation "Dual" => AddChar G ℂ
local notation "Rows" => Fin n → G
local notation "Test" => (Fin n → G) → G → Bits n → ℝ

variable {u h a : ℕ}

theorem mean_bound (χ : Dual) (hw : 0 < w) (ho : w*(4*w) < addOrderOf χ)
    (hn : 256*w^4*(w+2*u) ≤ n)
    (J : Rows → K → ℝ) (h : ∀ T, Random w (J T)) :
    (𝔼 T, ‖signal χ T (J T)‖) ≤ (1/2:ℝ)^u := by
  apply le_of_sq_le_sq _ (by positivity)
  refine (NativeCube.mean_power 1 _).trans ?_
  refine (Finset.expect_le_expect fun T _ ↦ (h T).bound hw χ T).trans ?_
  rw [← Finset.mul_expect,product_mean (fun _ : Fin n ↦ fun x ↦ ratio w (χ x))]
  simp only [ratio_mean χ hw ho,Finset.prod_const,card_univ,Fintype.card_fin]
  exact budget hw hn

theorem compare (D : G → G) (hd : NativeCube.Representative h D)
    (hg : ∀ x : G, (2^a : ℕ) • x = 0) (J : Test)
    (hw : 0 < w) (ho : w*(4*w) ≤ 2^h) (hn : 256*w^4*(w+2*u) ≤ n)
    (hj : ∀ T z, Random w (J T z)) :
    |WalshBand.contrast D J| ≤ Fintype.card G * (1/2:ℝ)^u := by
  refine comparison D hd hg _ (by positivity) ?_
  intro χ hχ
  rw [Finset.expect_comm]
  exact Finset.expect_le univ_nonempty fun z _ ↦
    mean_bound χ hw (ho.trans_lt hχ) hn (fun T ↦ J T z) fun T ↦ hj T z

end

/-! ## Security of the fresh key when every orientation can be read once -/

section

open GSWSelfKey GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters StoredParity.Circuit
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Small Hard)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot smaller)
open GSWStoredSecurityView GSWMixedStoredView
open NativeBias (pay)
open WalshBand (term average pointwise contrast scale_cancel)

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

def Fits (w : ℕ) := 0 < w ∧ w*(4*w) ≤ 2^height k ∧ 256*w^4*(w+2*(u)) ≤ N

theorem finite (hw : Fits k w) (J : Test) (hj : ∀ T z, Random w (J T z)) :
    |contrast low J| ≤ Half :=
  (compare _ (NativeCube.representative k _) (exponent k) J
    hw.1 hw.2.1 hw.2.2 hj).trans_eq (scale_cancel k)

theorem threshold (hk : ScaleOK) (hr : readyAt) (hx : extra)
    (hw : Fits k w) (d : offer) (hj : ∀ X, Random w (row k d X)) :
    |term k hk (family k d)| ≤ (Half + Half) + Half := by
  let D := family k d
  have h (X) : Random w (pay k D X) := by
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
    (h : ∀ᶠ i in atTop, ∃ a, Fits i a ∧ ∀ X, Random a (row i (d i) X)) :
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

end FormalProof4FHE.LWE.GSWOneCircular.WalshMachine
