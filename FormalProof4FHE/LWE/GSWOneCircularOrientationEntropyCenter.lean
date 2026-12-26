import FormalProof4FHE.LWE.GSWOneCircularPivotSpectrumThreshold

/-! # Truncating the binary entropy and averaging by exact character moments -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.OrientationEntropy
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)
open Parity (combine flipBy walsh)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice (coefficient inversion)
open WalshProduct (coin coin_nonneg coin_sum moment_exact product_mean factor_sq
  energy factor signal)
open Real (log exp)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open NativeDisclosure (restored)
open ProjectionCells (response)
open OrientationBudget (rounds ratio)

/-! ## A uniform truncation error for the binary entropy terms -/

section

/-- First m terms for −log x around one, with the endpoint zero
handled after multiplying by x. -/
noncomputable def series (m : ℕ) (x : ℝ) :=
  ∑ j ∈ Finset.range m, (1-x)^(j+1)/(j+1:ℝ)

noncomputable def tail (m : ℕ) (x : ℝ) := -log x - series m x

theorem tail_one (m : ℕ) : tail m 1 = 0 := by simp [tail,series]

theorem derivative (m : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (tail m) (-((1-x)^m)/x) x := by
  induction m with
  | zero =>
    rw [show tail 0 = -log by funext u; simp [tail,series],pow_zero,neg_div,one_div]
    exact (Real.hasDerivAt_log hx.ne').neg
  | succ m ih =>
    have hh := ih.sub ((((hasDerivAt_id' x).const_sub 1).pow (m+1)).div_const (m+1:ℝ))
    have ht : tail (m+1) = fun y ↦ tail m y - (1-y)^(m+1)/(m+1:ℝ) := by
      funext y
      rw [tail,tail,series,series,Finset.sum_range_succ,sub_add_eq_sub_sub]
    rw [ht]
    convert hh using 1
    rw [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ]
    field_simp
    ring

theorem weighted (m : ℕ) {x : ℝ} (hx : 0 < x) (hu : x ≤ 1) :
    (m+1:ℝ)*x*(1-x)^m ≤ 1 := by
  have hn := sub_nonneg.mpr hu
  have he : (m+1:ℝ)*(1-x)^m ≤ ∑ i ∈ Finset.range (m+1), (1-x)^i := by
    have hs := Finset.sum_le_sum (s := Finset.range (m+1)) (f := fun _ ↦ (1-x)^m)
      (g := fun i ↦ (1-x)^i) (fun i hi ↦ pow_le_pow_of_le_one hn (by linarith)
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
    simpa using hs
  rw [mul_comm _ x,mul_assoc]
  apply (mul_le_mul_of_nonneg_left he hx.le).trans
  have hh := mul_neg_geom_sum (1-x) (m+1)
  rw [sub_sub_cancel] at hh
  rw [hh]
  exact sub_le_self _ (pow_nonneg hn _)

theorem below {f f' : ℝ → ℝ}
    (h : ∀ x ∈ Set.Ioc (0:ℝ) 1, HasDerivAt f (f' x) x)
    (hn : ∀ x ∈ Set.Ioc (0:ℝ) 1, f' x ≤ 0)
    {x : ℝ} (hx : 0 < x) (hu : x ≤ 1) : f 1 ≤ f x := by
  have hm : AntitoneOn f (Set.Ioc 0 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc ..)
      (fun u hh ↦ (h u hh).continuousAt.continuousWithinAt)
      (fun u hh ↦ (h u (interior_subset hh)).hasDerivWithinAt)
      (fun u hh ↦ hn u (interior_subset hh))
  exact hm ⟨hx,hu⟩ ⟨zero_lt_one,le_rfl⟩ hu

theorem truncate (m : ℕ) {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    0 ≤ x * (-log x) - x * series m x ∧ x * (-log x) - x * series m x ≤ 1/(m+1:ℝ) := by
  rw [← mul_sub,← tail]
  rcases eq_or_lt_of_le hx with h|h
  · rw [← h,zero_mul]
    exact ⟨le_rfl,by positivity⟩
  constructor
  · have ht := below (f := tail m) (f' := fun u ↦ -((1-u)^m)/u)
      (fun _ hh ↦ derivative m hh.1) (fun u hh ↦ div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (pow_nonneg (sub_nonneg.mpr hh.2) _)) hh.1.le) h hu
    rw [tail_one] at ht
    exact mul_nonneg h.le ht
  let a := 1/(m+1:ℝ)
  have hd (u : ℝ) (hh : u ∈ Set.Ioc (0:ℝ) 1) :=
    ((hasDerivAt_const u a).div (hasDerivAt_id' u) hh.1.ne').sub (derivative m hh.1)
  have ht := below hd (by
    intro u hh
    have := hh.1
    have he := weighted m hh.1 hh.2
    unfold a
    field_simp
    linarith) h hu
  change a/1 - tail m 1 ≤ a/x - tail m x at ht
  rw [tail_one,div_one,sub_zero] at ht
  rw [mul_comm,← le_div_iff₀ h]
  linarith [show 0 < a by unfold a; positivity]

end

/-! ## A common entropy estimate for all characters of sufficiently high order -/

section

variable {n : ℕ}

variable {G : Type} [AddCommGroup G] [Fintype G]
local notation "Dual" => AddChar G ℂ

noncomputable def central (j : ℕ) : ℝ := j.centralBinom / (4:ℝ)^j

noncomputable def center (m : ℕ) :=
  2 * ∑ j ∈ Finset.range m, (central (j+1) - central (j+2)) / (j+1:ℝ)

noncomputable def loss (z : ℂ) := ∑ b, coin z b * (-log (coin z b))

theorem other {z : ℂ} (hz : ‖z‖ = 1) (b : Bool) : 1 - coin z b = coin z (!b) := by
  rw [← coin_sum hz,Fintype.sum_bool]
  cases b <;> simp

theorem mixed (χ : Dual) (b : Bool) (j : ℕ) (ho : j+1 < addOrderOf χ) :
    (𝔼 x, coin (χ x) b * (1-coin (χ x) b)^j) = central j - central (j+1) := by
  have he (z : ℂ) (hz : ‖z‖ = 1) :
      coin z b * (1-coin z b)^j = coin z (!b)^j - coin z (!b)^(j+1) := by
    rw [← other hz b,pow_succ]
    ring
  simp only [he _ (χ.norm_apply _),Finset.expect_sub_distrib,
    moment_exact (show j < addOrderOf χ by omega),moment_exact ho,central]

theorem truncated (χ : Dual) (m : ℕ) (ho : m+1 < addOrderOf χ) :
    (𝔼 x, ∑ b, coin (χ x) b * series m (coin (χ x) b)) = center m := by
  simp only [series,Finset.mul_sum,← mul_div_assoc,Finset.expect_sum_comm,
    ← Finset.expect_div]
  have he (b : Bool) (j : ℕ) (hj : j ∈ Finset.range m) :=
    mixed χ b (j+1) (by have := Finset.mem_range.mp hj; omega)
  rw [Fintype.sum_bool,center,two_mul]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun j hj ↦ by rw [he true j hj])
    (Finset.sum_congr rfl fun j hj ↦ by rw [he false j hj])

theorem entropy (χ : Dual) (m : ℕ) (ho : m+1 < addOrderOf χ) :
    |(𝔼 x, loss (χ x)) - center m| ≤ 2/(m+1:ℝ) := by
  rw [← truncated χ m ho,← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun x _ ↦ ?_)
  have hh (b : Bool) := truncate m (coin_nonneg (χ x) b) (PivotSpectrum.coin_le (χ.norm_apply x) b)
  rw [loss,← Finset.sum_sub_distrib,Fintype.sum_bool,abs_of_nonneg
    (add_nonneg (hh true).1 (hh false).1),show (2:ℝ) = 1+1 by norm_num,add_div]
  exact add_le_add (hh true).2 (hh false).2

end

end FormalProof4FHE.LWE.GSWOneCircular.OrientationEntropy
