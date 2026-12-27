import FormalProof4FHE.LWE.GSWOneCircularLevelExactParityBound

/-! # Unit upper bound for a weighted Hamming level -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.LevelExact
open Prediction NativeLevel
open NativeMoment (ones)

/-! ## Power sums of minority probabilities -/

section

variable {I : Type} [Fintype I]
local notation "sz" => Fintype.card I
variable {p : I → Bool → ℝ} {δ : ℝ} {a : ℕ}

theorem exponent {m : ℕ} (hm : 0 < m) (hδ : δ*(m:ℝ) = a) (hb : (16*2^(a+10))^2 ≤ m) :
    4*δ ≤ 1 ∧ (m:ℝ)^δ ≤ 2 := by
  have hp : 0 < (m:ℝ) := by positivity
  have hs : 16*(a:ℝ) ≤ Real.sqrt m := by
    rw [Real.le_sqrt (by positivity) hp.le]
    have ha : a ≤ 2^(a+10) := le_trans (Nat.le_add_right _ _) Nat.lt_two_pow_self.le
    exact_mod_cast (Nat.pow_le_pow_left (Nat.mul_le_mul_left 16 ha) 2).trans hb
  have hu : Real.sqrt m ≤ m := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨hp.le,le_self_pow₀ (by exact_mod_cast hm : (1:ℝ) ≤ m) (by decide)⟩
  constructor
  · apply le_of_mul_le_mul_right _ hp
    rw [mul_assoc,hδ]
    linarith
  rw [Real.rpow_def_of_pos hp]
  apply half_exp
  apply le_of_mul_le_mul_right _ hp
  have hl := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hp)
  rw [Real.log_sqrt hp.le] at hl
  rw [mul_assoc,mul_assoc,hδ]
  nlinarith [Real.sq_sqrt hp.le, Real.sqrt_nonneg (m:ℝ)]

theorem jensen {t : I → ℝ} (ht : ∀ i, 0 ≤ t i) (hd : 0 ≤ δ) (hl : 4*δ ≤ 1)
    (hm : 0 < sz) :
    (∑ i, (t i)^(1-δ)) ≤ (sz:ℝ)^δ * (∑ i, t i)^(1-δ) := by
  have hp : 0 < (sz:ℝ) := by positivity
  have hj := (Real.concaveOn_rpow (by linarith : 0 ≤ 1-δ) (by linarith)).le_map_sum
    (t := Finset.univ) (p := t) (w := fun _ ↦ (sz:ℝ)⁻¹)
    (fun _ _ ↦ by positivity) (by simp [hp.ne']) (fun i _ ↦ ht i)
  simp only [smul_eq_mul,← Finset.mul_sum] at hj
  rw [← div_eq_inv_mul,← div_eq_inv_mul,
    Real.div_rpow (Finset.sum_nonneg fun i _ ↦ ht i) hp.le] at hj
  refine (div_le_iff₀ hp).mp hj |>.trans_eq ?_
  rw [Real.rpow_sub hp,Real.rpow_one]
  field_simp

theorem minority (hd : 0 ≤ δ) (hm : 0 < sz) (hδ : δ*(sz:ℝ) = a)
    (hb : (16*2^(a+10))^2 ≤ sz) (h : Normal p) (hs : (∑ i, light p i) ≤ 1/65536) :
    (∑ i, (light p i)^(1-δ))^2 ≤ (∑ i, light p i)/4 := by
  let S := ∑ i, light p i
  have hn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ light_nonneg h i
  obtain ⟨hl,hu⟩ := exponent hm hδ hb
  have he : S^(1-δ) ≤ S^(3/4:ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge_of_imp hn (hs.trans (by norm_num)) (by linarith)
      (by intro _ hz; linarith)
  have hx := (jensen (light_nonneg h) hd hl hm).trans
    (mul_le_mul hu he (Real.rpow_nonneg hn _) (by norm_num))
  refine (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ ↦
    Real.rpow_nonneg (light_nonneg h i) _) hx 2).trans ?_
  rw [mul_pow,← Real.rpow_mul_natCast hn,
    show (3/4:ℝ)*↑(2:ℕ) = 1+1/2 by norm_num,
    Real.rpow_add_of_nonneg hn (by norm_num) (by norm_num),
    Real.rpow_one,← Real.sqrt_eq_rpow]
  have hv : Real.sqrt S ≤ 1/16 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,hs.trans (by norm_num)⟩
  change (2:ℝ)^2*(S*Real.sqrt S) ≤ S/4
  nlinarith

end

/-! ## Bounding parity on an almost deterministic product -/

section

variable {I : Type} [Fintype I]
local notation "sz" => Fintype.card I
local notation "L" => I → Bool
variable {p : I → Bool → ℝ} {δ : ℝ} {a : ℕ}

theorem major {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x+y = 1) (hl : 2*δ ≤ 1) :
    y^(1-δ) ≤ 1-x/2 := by
  have hv : y^(1-δ) ≤ y^(1/2:ℝ) := Real.rpow_le_rpow_of_exponent_ge_of_imp hy
    (by linarith) (by linarith) (by intro _ hz; linarith)
  rw [← Real.sqrt_eq_rpow] at hv
  exact hv.trans (Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩)

theorem one_coin {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x+y = 1) (hl : 2*δ ≤ 1) :
    x^(1-δ)+y^(1-δ) ≤ Real.exp (-(min x y)/2 + (min x y)^(1-δ)) ∧
    |x^(1-δ)-y^(1-δ)| ≤ Real.exp (-(min x y)/2 - (min x y)^(1-δ)) := by
  constructor
  · refine le_trans ?_ (Real.add_one_le_exp _)
    rcases le_total x y with he|he
    · rw [min_eq_left he]
      linarith [major hx hy h hl]
    rw [min_eq_right he]
    linarith [major hy hx (by linarith) hl]
  refine le_trans ?_ (Real.add_one_le_exp _)
  rcases le_total x y with he|he
  · rw [min_eq_left he,abs_of_nonpos (sub_nonpos.mpr (Real.rpow_le_rpow hx he (by linarith)))]
    linarith [major hx hy h hl]
  rw [min_eq_right he,abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hy he (by linarith)))]
  linarith [major hy hx (by linarith) hl]

theorem exponential {x : ℝ} (hx : x < 1) : Real.exp x ≤ 1/(1-x) := by
  rw [← neg_neg x,Real.exp_neg,← one_div,neg_neg]
  exact one_div_le_one_div_of_le (by linarith) (Real.one_sub_le_exp_neg x)

theorem combine {S T : ℝ} (h : 0 ≤ S) (ht : T^2 ≤ S/4) :
    Real.exp (-S/2+T) + Real.exp (-S/2-T) ≤ 2 := by
  have hf : -S/2+T < 1 := by nlinarith
  have hg : -S/2-T < 1 := by nlinarith
  refine (add_le_add (exponential hf) (exponential hg)).trans ?_
  rw [div_add_div _ _ (sub_pos.mpr hf).ne' (sub_pos.mpr hg).ne',
    div_le_iff₀ (mul_pos (sub_pos.mpr hf) (sub_pos.mpr hg))]
  nlinarith

theorem light_case (hd : 0 ≤ δ) (hl : 2*δ ≤ 1) (hm : 0 < sz)
    (hδ : δ*(sz:ℝ) = a) (hb : (16*2^(a+10))^2 ≤ sz)
    (h : Normal p) (c : ℕ) (hs : (∑ i, light p i) ≤ 1/65536) :
    (∑ x : L, (∏ i, p i (x i) ^ (1-δ)) * hit c x) ≤ 1 := by
  let f := fun i b ↦ p i b ^ (1-δ)
  have hf : ∀ i b, 0 ≤ f i b := fun i b ↦ Real.rpow_nonneg (h.1 i b) _
  have he := combine (Finset.sum_nonneg fun i _ ↦ light_nonneg h i)
    (minority hd hm hδ hb h hs)
  rw [← Finset.sum_neg_distrib,Finset.sum_div,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib,Real.exp_sum,Real.exp_sum] at he
  have hp := parity f hf c
  have hu : 2 * (∑ x, law f x * hit c x) ≤ 2 := by
    refine hp.trans (le_trans (add_le_add ?_ ?_) he)
    · exact Finset.prod_le_prod₀ (fun i _ ↦ add_nonneg (hf i _) (hf i _)) fun i _ ↦
        (one_coin (h.1 i _) (h.1 i _) (h.2 i) hl).1
    exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦
      (one_coin (h.1 i _) (h.1 i _) (h.2 i) hl).2
  change (∑ x, law f x * hit c x) ≤ 1
  linarith

/-- The tilted weight of a slice is at most one, including for point masses. -/
theorem level (hd : 0 ≤ δ) (hl : 2*δ ≤ 1) (hm : 0 < sz)
    (hδ : δ*(sz:ℝ) = a) (hb : (16*2^(a+10))^2 ≤ sz)
    (h : Normal p) (c : ℕ) :
    (∑ x : L, (∏ i, p i (x i) ^ (1-δ)) * hit c x) ≤ 1 := by
  rcases le_total (∑ i, light p i) (1/65536) with hs|hs
  · exact light_case hd hl hm hδ hb h c hs
  exact moderate hd hl hm hδ hb h c hs

end

end FormalProof4FHE.LWE.GSWOneCircular.LevelExact
