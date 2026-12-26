import FormalProof4FHE.LWE.GSWOneCircularSwitchMarginSample

/-! # Averaging shifted secrets before testing for singularity -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Reindexed.Dominance.CommonShift
open Restriction GSWSelfKey GSWSampling Prediction Extrapolate Interaction

variable {n q N l : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p R rounds : ℕ)
  (D : Observer g n p)
local notation "η" => UniformInterval.sample q R rounds
local notation "Mat" => Masks q n (errorCount g n p)
local notation "Coin" => Bits n × Mat

noncomputable def draw (x y : Bits n) (w : Coin) :=
  let r := Parity.combine w.1 x
  let t := Parity.combine w.1 y
  let v := vecMul (binaryEmbed r) w.2
  Mask.smooth g p η D w.2 (v + -reset g p t) - Mask.smooth g p η D w.2 v

theorem unit_bound (x y : Bits n) (w : Coin) : |draw g p R rounds D x y w| ≤ 1 := by
  have hp (Y : ProbComp Bool) : (Pr[= true | Y]).toReal ≤ 1 := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one
  simp only [draw,Mask.smooth,abs_sub_le_iff]
  exact ⟨(sub_le_self _ ENNReal.toReal_nonneg).trans (hp _),
    (sub_le_self _ ENNReal.toReal_nonneg).trans (hp _)⟩

noncomputable def value (x : Bits n) := 𝔼 r, shifted g p R rounds D r x

theorem mean (x y : Bits n) :
    (𝔼 w, draw g p R rounds D x y w) = value g p R rounds D (Parity.combine x y) := by
  rw [← Finset.univ_product_univ,Finset.expect_product,value]
  refine Fintype.expect_equiv (Parity.flipBy x) _ _ fun u ↦ ?_
  have hu : Parity.flipBy x u = Parity.combine u x := by
    funext i; simp [Parity.flipBy,Parity.combine,Bool.xor_comm]
  have hx : Parity.combine (Parity.combine u x) (Parity.combine x y) = Parity.combine u y := by
    funext i; simp [Parity.combine]
  have ha (a b : Fin (errorCount g n p) → ZMod q) : -a + (b + a) = b := by abel
  simp only [hu,shifted,hx,gap,response,average,ha,neg_add_cancel,add_zero,draw,
    Finset.expect_sub_distrib]

variable (X : Fin N → Bits n) (W : Fin l → Bits n × Masks q n (errorCount g n p))
local notation "F" => value g p R rounds D
local notation "H" => draw g p R rounds D

noncomputable def empirical : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ 𝔼 t, H (X i) (X j) (W t)

noncomputable def residual (i j : Fin N) :=
  empirical g p R rounds D X W i j - F (Parity.combine (X i) (X j))

theorem deviation [NeZero l] (i j : Fin N) :
    (𝔼 W : Fin l → Coin, (residual g p R rounds D X W i j)^2) ≤ 4 / (l:ℝ) := by
  simp only [residual,empirical,Matrix.of_apply,← mean]
  exact MarginSample.variance _ (unit_bound g p R rounds D _ _) l

theorem offdiag {b : ℝ} (hb : (𝔼 x, |F x|) ≤ b) (i j : Fin N) (hij : i ≠ j) :
    (𝔼 X : Fin N → Bits n, |F (Parity.combine (X i) (X j))|) ≤ b := by
  rw [resample i (fun X ↦ |F (Parity.combine (X i) (X j))|)]
  refine Finset.expect_le Finset.univ_nonempty fun X _ ↦ ?_
  simp only [Function.update_self,Function.update_of_ne (Ne.symm hij)]
  refine le_trans (le_of_eq ?_) hb
  refine Fintype.expect_equiv (Parity.flipBy (X j)) _ _ fun x ↦ ?_
  have he : Parity.flipBy (X j) x = Parity.combine x (X j) := by
    funext t; simp [Parity.flipBy,Parity.combine,Bool.xor_comm]
  rw [he]

def close (M : Matrix (Fin N) (Fin N) ℝ) (δ : ℝ) :=
  ∃ E : Matrix (Fin N) (Fin N) ℝ, (∀ i j, |E i j| ≤ δ) ∧ (M + E).det = 0

open scoped Classical in
noncomputable def passed (M : Matrix (Fin N) (Fin N) ℝ) (δ : ℝ) : ℝ :=
  if close M δ then 1 else 0

theorem small [NeZero N] (M : Matrix (Fin N) (Fin N) ℝ) {δ : ℝ}
    (h : ∀ i j, |M i j| ≤ δ) : passed M δ = 1 := by
  classical
  rw [passed,ite_eq_left]
  exact ⟨-M,by simpa using h,by simp⟩

theorem far [NeZero N] (M : Matrix (Fin N) (Fin N) ℝ) {δ a : ℝ}
    (ha : 2 * (N:ℝ) * δ < |a|)
    (h : ∀ i j, |M i j - (if i = j then a else 0)| ≤ δ) : passed M δ = 0 := by
  classical
  rw [passed,ite_eq_right]
  rintro ⟨E,he,hz⟩
  apply (det_ne_zero_of_sum_row_lt_diag _ : (M+E).det ≠ 0) hz
  intro i
  have hu : ∑ j ∈ Finset.univ.erase i, ‖(M+E) i j‖ ≤
      ∑ _j ∈ Finset.univ.erase i, 2 * δ := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hij := Ne.symm (Finset.mem_erase.mp hj).1
    have hm := h i j
    rw [ite_eq_right hij,sub_zero] at hm
    rw [Real.norm_eq_abs,Matrix.add_apply]
    linarith [abs_add_le (M i j) (E i j),he i j]
  have hc : (∑ _j ∈ Finset.univ.erase i, 2 * δ) + 2 * δ = (N:ℝ) * (2*δ) := by
    rw [Finset.sum_erase_add _ (fun _ ↦ 2 * δ) (Finset.mem_univ i)]
    simp
  have hm := h i i
  rw [ite_eq_left rfl] at hm
  rw [Real.norm_eq_abs,Matrix.add_apply]
  have h1 : |a| ≤ |M i i| + δ := by linarith [abs_sub_abs_le_abs_sub a (M i i),abs_sub_comm a (M i i)]
  have h2 := abs_sub_abs_le_abs_sub (M i i) (-E i i)
  rw [abs_neg,sub_neg_eq_add] at h2
  linarith [he i i]

noncomputable def charge (δ : ℝ) (i j : Fin N) :=
  (residual g p R rounds D X W i j)^2 / (δ/4)^2 +
    if i = j then 0 else |F (Parity.combine (X i) (X j))| / (δ/4)

noncomputable def total (δ : ℝ) := ∑ i, ∑ j, charge g p R rounds D X W δ i j

local notation "M" => empirical g p R rounds D X W
local notation "a₀" => F Parity.emptyBits

theorem positive {δ : ℝ} (hd : 0 < δ) (i j : Fin N) :
    0 ≤ charge g p R rounds D X W δ i j := by unfold charge; split <;> positivity

theorem accurate {δ : ℝ} (hd : 0 < δ) (ht : total g p R rounds D X W δ < 1)
    (i j : Fin N) : |M i j - (if i = j then a₀ else 0)| ≤ δ/2 := by
  have hu : charge g p R rounds D X W δ i j < 1 :=
    lt_of_le_of_lt ((Finset.single_le_sum (f := charge g p R rounds D X W δ i)
      (fun _ _ ↦ positive _ _ _ _ _ _ _ hd _ _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i ↦ ∑ j, charge g p R rounds D X W δ i j)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ positive _ _ _ _ _ _ _ hd _ _)
        (Finset.mem_univ i))) ht
  unfold charge at hu
  have hr : (residual g p R rounds D X W i j)^2 / (δ/4)^2 < 1 :=
    lt_of_le_of_lt (le_add_of_nonneg_right (by split <;> positivity)) hu
  rw [div_lt_one (by positivity)] at hr
  have hv : |residual g p R rounds D X W i j| ≤ δ/4 := by
    nlinarith [sq_abs (residual g p R rounds D X W i j)]
  unfold residual at hv
  split
  next hij =>
    subst j
    have hx : Parity.combine (X i) (X i) = Parity.emptyBits := by
      funext u; simp [Parity.combine,Parity.emptyBits]
    rw [hx] at hv
    linarith
  next hij =>
    rw [ite_eq_right hij] at hu
    have hf : |F (Parity.combine (X i) (X j))| / (δ/4) < 1 :=
      lt_of_le_of_lt (le_add_of_nonneg_left (by positivity)) hu
    rw [div_lt_one (by positivity)] at hf
    rw [sub_zero]
    linarith [abs_sub_abs_le_abs_sub (M i j) (F (Parity.combine (X i) (X j)))]

theorem expected [NeZero l] {b δ : ℝ} (hd : 0 < δ) (hb : (𝔼 x, |F x|) ≤ b) :
    (𝔼 X : Fin N → Bits n, 𝔼 W : Fin l → Coin, total g p R rounds D X W δ) ≤
      (N:ℝ) * (N * (4 / l / (δ/4)^2 + b / (δ/4))) := by
  simp only [total,Finset.expect_sum_comm]
  refine le_trans (b := ∑ _i : Fin N, ∑ _j : Fin N, (4 / (l:ℝ) / (δ/4)^2 + b / (δ/4)))
    (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_) (by simp [mul_add])
  simp only [charge,Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
  apply add_le_add
  · refine Finset.expect_le Finset.univ_nonempty fun X _ ↦ ?_
    rw [← Finset.expect_div]
    exact div_le_div_of_nonneg_right (deviation _ _ _ _ _ _ _ _) (sq_nonneg _)
  by_cases hij : i = j
  · simp only [hij,ite_true,Fintype.expect_const]
    exact div_nonneg ((Finset.expect_nonneg fun _ _ ↦ abs_nonneg _).trans hb) (by positivity)
  simp only [hij,ite_false,← Finset.expect_div]
  exact div_le_div_of_nonneg_right (offdiag _ _ _ _ _ hb i j hij) (by positivity)

noncomputable def probability (N l : ℕ) (δ : ℝ) :=
  𝔼 X : Fin N → Bits n, 𝔼 W : Fin l → Coin, passed (empirical g p R rounds D X W) δ

theorem sandwich [NeZero N] {δ : ℝ} (hd : 0 < δ)
    (lo : |a₀| ≤ δ/2) :
    1 - passed M δ ≤ total g p R rounds D X W δ := by
  by_cases ht : total g p R rounds D X W δ < 1
  · have hm : ∀ i j, |M i j| ≤ δ := by
      intro i j
      have h := accurate g p R rounds D X W hd ht i j
      split at h
      · linarith [abs_sub_abs_le_abs_sub (M i j) a₀]
      rw [sub_zero] at h
      linarith
    rw [small _ hm,sub_self]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ positive _ _ _ _ _ _ _ hd _ _
  unfold passed
  split <;> linarith

theorem separated [NeZero N] {δ : ℝ} (hd : 0 < δ)
    (hi : 2 * (N:ℝ) * δ < |a₀|) :
    passed M δ ≤ total g p R rounds D X W δ := by
  by_cases ht : total g p R rounds D X W δ < 1
  · rw [far M hi (fun i j ↦ (accurate g p R rounds D X W hd ht i j).trans (half_le_self hd.le))]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ positive _ _ _ _ _ _ _ hd _ _
  unfold passed
  split <;> linarith

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

def countDraws (N k j : ℕ) := 512 * N^4 * ((k+1)^(j+1))^2

instance [NeZero N] (k j : ℕ) : NeZero (countDraws N k j) :=
  ⟨by have h := NeZero.pos N; unfold countDraws; positivity⟩

noncomputable def radius (N k j : ℕ) := MarginSample.precision j k / N

theorem scale (k j : ℕ) [NeZero N] (b : ℝ) :
    (N:ℝ) * (N * (4 / (countDraws N k j:ℝ) / (radius N k j/4)^2 +
      b / (radius N k j/4))) =
      1/8 + 4 * (N:ℝ)^3 * ((k:ℝ)+1)^(j+1) * b := by
  simp only [countDraws,radius,MarginSample.precision,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
  have h : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  field_simp
  ring

theorem polynomial_bound {b : ℕ → ℝ} (hb : negligible (fun k ↦ ENNReal.ofReal (b k)))
    (P : Polynomial ℕ) :
    ∀ᶠ k in Filter.atTop, ((P.eval k : ℕ):ℝ) * b k ≤ 1/8 := by
  have hz := (negligible_polynomial_mul hb P) 0
  simp only [pow_zero,one_mul] at hz
  filter_upwards [hz.eventually (gt_mem_nhds
    (show (0:ℝ≥0∞) < ENNReal.ofReal (1/8) by positivity))] with k hk
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hk
  exact (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 1/8)).mp hk.le

variable {P : Polynomial ℕ} (D : ∀ k, ViewObserver k) (U : Polynomial ℕ)
  [∀ k, NeZero (U.eval k)]

noncomputable def chance (j k : ℕ) :=
  probability (native k) (publicSamples k) (wideRadius k) (retries k) (D k)
    (U.eval k) (countDraws (U.eval k) k j) (radius (U.eval k) k j)

theorem concentration (hl : Hard cubic) (hd : Small D P) (j : ℕ) :
    ∀ᶠ k in Filter.atTop,
      let C := advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k)
      (C ≤ radius (U.eval k) k j / 2 → 3/4 ≤ chance D U j k) ∧
      (2 * MarginSample.precision j k < C → chance D U j k ≤ 1/4) := by
  obtain ⟨b,hb,hu⟩ := Reindexed.direct D hl hd
  filter_upwards [polynomial_bound hb (4 * U^3 * (Polynomial.X+1)^(j+1))] with k hk
  simp only [Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_add,
    Polynomial.eval_X,Polynomial.eval_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    Nat.cast_add,Nat.cast_one] at hk
  have hN : 0 < ((U.eval k:ℕ):ℝ) := by exact_mod_cast NeZero.pos (U.eval k)
  have hd' : 0 < radius (U.eval k) k j := by unfold radius MarginSample.precision; positivity
  have hm : (𝔼 x, |profile D k x|) ≤ b k := by
    rw [exterior_mean (Prefix.splitAt (Block.fits k))]
    refine Finset.expect_le Finset.univ_nonempty fun c _ ↦ ?_
    refine le_trans (Finset.expect_le_expect fun s _ ↦ Finset.abs_expect_le _ _) ?_
    have he := hu k (Prefix.splitAt (Block.fits k)) c
    refine le_trans ?_ he
    exact Finset.expect_le_expect fun _ _ ↦ le_abs_self _
  have he := expected (N := U.eval k) (l := countDraws (U.eval k) k j)
    (native k) (publicSamples k) (wideRadius k) (retries k) (D k) hd' hm
  rw [scale] at he
  have hn : 2 * ((U.eval k:ℕ):ℝ) * radius (U.eval k) k j =
      2 * MarginSample.precision j k := by unfold radius; field_simp
  dsimp only
  rw [fresh,Reindexed.original]
  constructor
  · intro h
    have hi := Finset.expect_le_expect (s := Finset.univ) (fun X _ ↦
      Finset.expect_le_expect (s := Finset.univ) (fun W _ ↦ sandwich
        (N := U.eval k) (l := countDraws (U.eval k) k j)
        (native k) (publicSamples k) (wideRadius k) (retries k) (D k) X W hd' h))
    simp only [Finset.expect_sub_distrib,Fintype.expect_const] at hi
    unfold chance probability
    linarith
  · intro h
    rw [← hn] at h
    refine le_trans (Finset.expect_le_expect fun X _ ↦ Finset.expect_le_expect fun W _ ↦
      separated _ _ _ _ _ X W hd' h) (he.trans ?_)
    linarith

private theorem test_decay (a : ℕ → ℝ) (C : ℕ → ℕ → ℝ)
    (ht : ∀ j, ∀ᶠ k in Filter.atTop,
      (a k ≤ radius (U.eval k) k j / 2 → 3/4 ≤ C j k) ∧
      (2 * MarginSample.precision j k < a k → C j k ≤ 1/4)) :
    negligible (fun k ↦ ENNReal.ofReal (a k)) ↔
    ∀ j, ∀ᶠ k in Filter.atTop, 1/2 ≤ C j k := by
  constructor
  · intro h j
    filter_upwards [polynomial_bound h (U * (Polynomial.X+1)^(j+1)),
      ht j] with k hk hc
    refine le_trans (by norm_num : (1:ℝ)/2 ≤ 3/4) (hc.1 ?_)
    simp only [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_add,
      Polynomial.eval_X,Polynomial.eval_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,
      Nat.cast_one] at hk
    have hN : 0 < ((U.eval k:ℕ):ℝ) := by exact_mod_cast NeZero.pos (U.eval k)
    unfold radius MarginSample.precision
    field_simp
    linarith
  intro h
  apply MarginSample.decay
  intro j
  refine ⟨fun _ ↦ 0,?_,?_⟩
  · simpa using (show negligible (fun _ ↦ (0:ℝ≥0∞)) from by
      intro d; simp only [mul_zero]; exact tendsto_const_nhds)
  filter_upwards [h j,ht j] with k hk hc
  have hp : 0 ≤ MarginSample.precision j k := by unfold MarginSample.precision; positivity
  refine le_trans (le_of_not_gt (fun hgt ↦ ?_ : ¬ 2 * MarginSample.precision j k <
    a k)) (by linarith)
  linarith [hc.2 hgt]

/-- The entire sampled square is tested. There is no selection of a
principal subset, and cancellation across secrets is preserved. -/
theorem circular_iff (hl : Hard cubic) (hd : Small D P) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k))) ↔
    ∀ j, ∀ᶠ k in Filter.atTop, 1/2 ≤ chance D U j k :=
  test_decay U _ (chance D U) (concentration D U hl hd)

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Reindexed.Dominance.CommonShift
