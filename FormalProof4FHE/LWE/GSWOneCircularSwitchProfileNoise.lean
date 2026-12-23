import FormalProof4FHE.LWE.GSWOneCircularSwitchProfile
import FormalProof4FHE.LWE.GSWOneCircularSketchNoisy

/-! # Fresh noise in the one-column sensitivity bound -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Column.Profile.Noise
open GSWSampling Restriction Prediction Extrapolate Interaction Security
  RecursiveQuadraticParameters GSWQuadraticPreimageParameters GSWSelfKey

section Finite
variable {n m q : ℕ} [NeZero q] (j : Fin m)
local notation "Mat" => Masks q n m
local notation "V" => (Fin m → ZMod q)
local notation "Phase" => (Bits n → V)

variable (a c : Bits n → ZMod q)

variable (p : ZMod q → ℝ) (G : Masks q n m → ZMod q → ℝ)

noncomputable def blur (B : Mat) (b : ZMod q) :=
  ∑ u, p u * G B (b+u)

noncomputable def contrast (s : Bits n) (B : Mat) (b : ZMod q) :=
  p (b - pos j a s B) - p (b - pos j c s B)

theorem orthogonal (s t : Bits n) (hst : s ≠ t) (b : ZMod q) :
    (𝔼 B : Mat, contrast j a c p s B b * contrast j a c p t B b) = 0 := by
  let z := fun s : Bits n ↦ fun l : Fin m ↦ if l = j then a s else 0
  let w := fun s : Bits n ↦ fun l : Fin m ↦ if l = j then c s else 0
  let F := fun (_ : Mat) (x : V) ↦ p (b - x j)
  have he (u : Bits n) (B : Mat) : contrast j a c p u B b = change z w F u B := by
    simp [contrast,pos,change,value,F,z,w]
  simp_rw [he]
  exact Column.orthogonal z w F (j := j) (by intro u l h; simp [z,w,h])
    (by intro _ _ _; rfl) s t hst

theorem norm_bound {β : ℝ} (hp : ∀ x, p x ∈ Set.Icc (0:ℝ) β) (ht : ∑ x, p x = 1)
    (s : Bits n) (B : Mat) : ∑ b, (contrast j a c p s B b)^2 ≤ 2*β := by
  have h (x : ZMod q) : ∑ b, p (b-x) = 1 :=
    (Fintype.sum_equiv (Equiv.subRight x) _ p (fun _ ↦ rfl)).trans ht
  refine le_trans (b := ∑ b, β * (p (b - pos j a s B) + p (b - pos j c s B)))
    (Finset.sum_le_sum fun b _ ↦ ?_) ?_
  · obtain ⟨ha,ha'⟩ := hp (b - pos j a s B)
    obtain ⟨hc,hc'⟩ := hp (b - pos j c s B)
    unfold contrast
    nlinarith
  rw [← Finset.mul_sum,Finset.sum_add_distrib,h,h]
  exact le_of_eq (by ring)

theorem pair (s : Bits n) (B : Mat) :
    ∑ b, contrast j a c p s B b * (G B b - 1/2) =
      blur p G B (pos j a s B) - blur p G B (pos j c s B) := by
  have he (x : ZMod q) :
      ∑ b, p (b-x) * (G B b - 1/2) = blur p G B x - ∑ u, p u * (1/2) := by
    rw [blur,← Finset.sum_sub_distrib]
    refine Fintype.sum_equiv (Equiv.subRight x) _ _ fun b ↦ ?_
    simp [mul_sub]
  simp only [contrast,sub_mul,Finset.sum_sub_distrib,he,sub_sub_sub_cancel_right]

noncomputable def combination (W : Bits n → ℝ) (B : Mat) (b : ZMod q) :=
  ∑ s, W s * contrast j a c p s B b

theorem pairing (W : Bits n → ℝ) :
    (𝔼 B, ∑ b, combination j a c p W B b * (G B b - 1/2)) =
      ∑ s, W s * gap j a c (blur p G) s := by
  simp only [combination,Finset.sum_mul,mul_assoc]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (ZMod q)))
    (t := (Finset.univ : Finset (Bits n)))]
  simp_rw [← Finset.mul_sum,pair]
  rw [Finset.expect_sum_comm]
  simp only [gap,Finset.mul_expect]

theorem combination_sq (W : Bits n → ℝ) (b : ZMod q) :
    (𝔼 B, (combination j a c p W B b)^2) =
      ∑ s, W s ^ 2 * 𝔼 B, (contrast j a c p s B b)^2 := by
  simp only [combination,sq,Finset.sum_mul,Finset.mul_sum,Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_eq_single s]
  · rw [Finset.mul_expect]
    exact Finset.expect_congr rfl fun B _ ↦ by ring
  · intro t _ ht
    have he (B : Mat) : W s * contrast j a c p s B b * (W t * contrast j a c p t B b) =
        W s * W t * (contrast j a c p s B b * contrast j a c p t B b) := by ring
    simp_rw [mul_comm (W t * contrast j a c p t _ b) (W s * contrast j a c p s _ b)]
    simp only [he,← Finset.mul_expect,orthogonal j a c p s t ht.symm,mul_zero]
  simp

theorem combination_bound {β : ℝ} (hp : ∀ x, p x ∈ Set.Icc (0:ℝ) β)
    (ht : ∑ x, p x = 1) (W : Bits n → ℝ) :
    (𝔼 B, ∑ b, (combination j a c p W B b)^2) ≤ 2*β * ∑ s, (W s)^2 := by
  rw [Finset.expect_sum_comm]
  simp_rw [combination_sq]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  rw [← Finset.mul_sum,← Finset.expect_sum_comm,mul_comm (2*β)]
  exact mul_le_mul_of_nonneg_left
    (Finset.expect_le Finset.univ_nonempty (fun B _ ↦ norm_bound j a c p hp ht s B)) (sq_nonneg _)


theorem energy {β : ℝ} (hβ : 0 < β) (hp : ∀ x, p x ∈ Set.Icc (0:ℝ) β)
    (ht : ∑ x, p x = 1) (hb : ∀ B b, G B b ∈ Set.Icc (0:ℝ) 1) :
    ∑ s, (gap j a c (blur p G) s)^2 ≤ (q:ℝ)*β/2 := by
  let W := gap j a c (blur p G)
  have hi : (𝔼 B, ∑ b, (4*β * (combination j a c p W B b * (G B b - 1/2)) -
      (combination j a c p W B b)^2)) ≤ (q:ℝ)*β^2 := by
    refine Finset.expect_le Finset.univ_nonempty fun B _ ↦ ?_
    refine le_trans (b := ∑ _ : ZMod q, β^2) (Finset.sum_le_sum fun b _ ↦ ?_) (by simp)
    have hh := hb B b
    have hl : (2 * G B b - 1)^2 ≤ 1 := by nlinarith [hh.1,hh.2]
    nlinarith [sq_nonneg (combination j a c p W B b - β*(2*G B b - 1)),
      mul_le_mul_of_nonneg_left hl (sq_nonneg β)]
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.expect_sub_distrib,
    ← Finset.mul_expect,pairing] at hi
  have hu := combination_bound j a c p hp ht W
  change (4*β * ∑ s, W s * W s) - _ ≤ _ at hi
  simp_rw [← sq] at hi
  change ∑ s, (W s)^2 ≤ _
  apply le_of_mul_le_mul_left _ hβ
  linarith

open Sketch.Noisy

def swap : Equiv.Perm ((Fin m → ZMod q) × ZMod q) where
  toFun z := (Function.update z.1 j z.2,z.1 j)
  invFun z := (Function.update z.1 j z.2,z.1 j)
  left_inv z := by simp
  right_inv z := by simp

variable (χ : ProbComp (ZMod q))

noncomputable def prob (b : ZMod q) := Pr[= b | χ].toReal

theorem prob_sum (hχ : Pr[⊥ | χ] = 0) : ∑ b, prob χ b = 1 := by
  unfold prob
  rw [← ENNReal.toReal_sum (fun _ _ ↦ probOutput_ne_top),sum_probOutput_eq_one hχ,
    ENNReal.toReal_one]

omit [NeZero q] in
theorem swap_mass (e : V) (b : ZMod q) :
    Sketch.Noisy.mass χ (Function.update e j b) * prob χ (e j) = Sketch.Noisy.mass χ e * prob χ b := by
  change (∏ l, prob χ (Function.update e j b l)) * _ = (∏ l, prob χ (e l)) * _
  have he : ∏ l ∈ Finset.univ.erase j, prob χ (Function.update e j b l) =
      ∏ l ∈ Finset.univ.erase j, prob χ (e l) := by
    refine Finset.prod_congr rfl fun l hl ↦ ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hl).1]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ (fun l ↦ prob χ (e l)) (Finset.mem_univ j),he,
    Function.update_self]
  ring

theorem iid (hχ : Pr[⊥ | χ] = 0) (f : V → ℝ) :
    ∑ b, prob χ b * (∑ e : V, Sketch.Noisy.mass χ e * f (Function.update e j b)) =
      ∑ e : V, Sketch.Noisy.mass χ e * f e := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs =>
    rw [← one_mul (∑ e : V, Sketch.Noisy.mass χ e * f e),← prob_sum χ hχ,Finset.sum_mul]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [← Fintype.sum_prod_type',← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (swap j) _ _ ?_
  rintro ⟨e,b⟩
  simp only [swap,Equiv.coe_fn_mk]
  rw [← mul_assoc,← mul_assoc,mul_comm (prob χ (e j)),swap_mass,mul_comm (prob χ b)]

variable (g : GSWGadget.Parameters q) (p₀ : ℕ) (D : Observer g n p₀)
local notation "M" => errorCount g n p₀
local notation "Raw" => Masks q n M
local notation "Body" => Fin M → ZMod q

noncomputable def plain (A : Raw) (x : Body) :=
  (Pr[= true | liftObserver g n p₀ D (A,x)]).toReal

noncomputable def partialAverage (l : Fin M) (A : Raw) (x : Body) :=
  ∑ e : Body, Sketch.Noisy.mass χ e * plain g p₀ D A (x + Function.update e l 0)

theorem bounded (hχ : Pr[⊥ | χ] = 0) (l : Fin M) (A : Raw) (x : Body) :
    partialAverage χ g p₀ D l A x ∈ Set.Icc (0:ℝ) 1 := by
  have hn (e : Body) : 0 ≤ Sketch.Noisy.mass χ e := Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  refine ⟨Finset.sum_nonneg fun e _ ↦ mul_nonneg (hn e) ENNReal.toReal_nonneg,?_⟩
  refine le_trans (b := ∑ e : Body, Sketch.Noisy.mass χ e) (Finset.sum_le_sum fun e _ ↦ ?_)
    (Sketch.Noisy.normalized χ hχ).le
  apply mul_le_of_le_one_right (hn e)
  change _ ≤ (1:ℝ≥0∞).toReal
  exact ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one

theorem factor (hχ : Pr[⊥ | χ] = 0) (l : Fin M) (A : Raw) (x : Body) :
    profile l (Mask.smooth g p₀ χ D) A x =
      blur (prob χ) (profile l (partialAverage χ g p₀ D l) A x) := by
  funext B b
  let C := Local.splice l A B
  let f := fun e : Body ↦ plain g p₀ D C (Function.update x l b + e)
  refine Eq.trans (b := ∑ e : Body, Sketch.Noisy.mass χ e * f e) ?_ ?_
  · rw [profile,Mask.smooth,probOutput_bind_eq_sum_fintype,ENNReal.toReal_sum (fun _ _ ↦
      ENNReal.mul_ne_top probOutput_ne_top probOutput_ne_top)]
    simp only [ProbComp.sampleIID,FiniteProduct.probOutput_fin_mOfFn,ENNReal.toReal_mul,
      ENNReal.toReal_prod]
    rfl
  rw [← iid l χ hχ f]
  refine Finset.sum_congr rfl fun u _ ↦ congrArg (prob χ u * ·) ?_
  refine Finset.sum_congr rfl fun e _ ↦ congrArg (Sketch.Noisy.mass χ e * ·) ?_
  apply congrArg (plain g p₀ D C)
  funext i
  by_cases hi : i = l <;> simp [hi]

theorem profile_energy (hχ : Pr[⊥ | χ] = 0) {β : ℝ} (hβ : 0 < β)
    (hp : ∀ x, prob χ x ≤ β) (l : Fin M) (A : Raw) (x : Body) :
    ∑ s, (peak l (Mask.smooth g p₀ χ D) A x s)^2 ≤ (q:ℝ)*β/2 := by
  choose u v hu using reach l (Mask.smooth g p₀ χ D) A x
  have he (s : Bits n) : peak l (Mask.smooth g p₀ χ D) A x s =
      |gap l u v (profile l (Mask.smooth g p₀ χ D) A x) s| := hu s
  simp_rw [he,sq_abs,factor χ g p₀ D hχ]
  exact energy l u v (prob χ) _ hβ (fun b ↦ ⟨ENNReal.toReal_nonneg,hp b⟩)
    (prob_sum χ hχ) (fun _ _ ↦ bounded χ g p₀ D hχ _ _ _)

end Finite

variable {k : ℕ}

theorem native_energy (hk : 1 ≤ k) (D : ViewObserver k) (l : Fin (count k))
    (A : Masks (modulus k) (dimension k) (count k)) (x : Fin (count k) → ZMod (modulus k)) :
    ∑ s, (peak l (Mask.smooth (native k) (publicSamples k) (fresh k) D) A x s)^2 ≤
      (2:ℝ)^k := by
  have hq : 0 < (modulus k:ℝ) := by exact_mod_cast NeZero.pos _
  have h := profile_energy (fresh k) (native k) (publicSamples k) D
    (UniformInterval.sample_total _ _ _) (β := (2:ℝ)^scale k / modulus k)
    (by positivity) (Sketch.Noisy.fresh_point k hk) l A x
  rwa [mul_div_cancel₀ _ hq.ne',scale,pow_succ,mul_div_cancel_right₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h

local notation "MatK" => Masks (modulus k) (dimension k) (count k)
local notation "VK" => Fin (count k) → ZMod (modulus k)
local notation "FK" => Mask.smooth (native k) (publicSamples k) (fresh k)

/-- The scale of the test for exceptional rows can now be increased
while keeping the same additive approximation error per column. -/
noncomputable def cutoff (k : ℕ) (η : ℝ) :=
  Real.sqrt ((modulus k:ℝ) / 2^k) * η

theorem cutoff_sq (k : ℕ) (η : ℝ) :
    cutoff k η ^ 2 = (modulus k:ℝ) / 2^k * η^2 := by
  rw [cutoff,mul_pow,Real.sq_sqrt (by positivity)]

theorem native_budget (hk : 1 ≤ k) (D : ViewObserver k) (l : Fin (count k)) (η : ℝ) :
    Budget l (FK D) (cutoff k η) η := by
  intro A x
  refine (mul_le_mul_of_nonneg_left (native_energy hk D l A x) (sq_nonneg _)).trans_eq ?_
  rw [cutoff_sq]
  field_simp

theorem sparse_columns (hk : 1 ≤ k) (D : ViewObserver k) (l : Fin (count k))
    (A : MatK) (x : VK) {τ : ℝ} (ht : 0 ≤ τ) :
    ((Finset.univ.filter (fun s ↦ τ ≤ peak l (FK D) A x s)).card : ℝ) * τ^2 ≤ (2:ℝ)^k := by
  let S := Finset.univ.filter (fun s ↦ τ ≤ peak l (FK D) A x s)
  refine le_trans (b := ∑ _ ∈ S, τ^2) (by simp [S]) ?_
  refine le_trans (b := ∑ s ∈ S, (peak l (FK D) A x s)^2)
    (Finset.sum_le_sum fun s hs ↦ pow_le_pow_left₀ ht (Finset.mem_filter.mp hs).2 2) ?_
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
    (fun _ _ _ ↦ sq_nonneg _)).trans (native_energy hk D l A x)

theorem sparse_rows (D : ViewObserver k) (l : Fin (count k))
    (z : Bits (dimension k) → VK) (A : MatK) (s : Bits (dimension k)) (η : ℝ)
    (hs : exceptional l (FK D) z (cutoff k η) A s) (R : ℝ) (hr : 0 < R) :
    let H := table l (FK D) z A
    let S := Finset.univ.filter fun t ↦ H s s ^ 2 ≤ R ^ 2 * H s t ^ 2
    η^2 * S.card < 2^k * R^2 := by
  intro H S
  have h := few l (FK D) z (cutoff k η) A s hs R hr
  change cutoff k η ^ 2 * (S.card : ℝ) < modulus k * R^2 at h
  have hq : 0 < (modulus k:ℝ) := by exact_mod_cast NeZero.pos _
  rw [cutoff_sq] at h
  field_simp at h
  linarith

theorem at_power (m : ℕ) (D : ViewObserver k) (l : Fin (count k))
    (z : Bits (dimension k) → VK) (A : MatK) (s : Bits (dimension k))
    (hs : exceptional l (FK D) z (cutoff k ((1/2)^m)) A s) (R : ℝ) (hr : 0 < R) :
    let H := table l (FK D) z A
    let S := Finset.univ.filter fun t ↦ H s s ^ 2 ≤ R ^ 2 * H s t ^ 2
    (S.card:ℝ) < 2^(m*2+k) * R^2 := by
  intro H S
  have h := sparse_rows D l z A s _ hs R hr
  change ((1/2:ℝ)^m)^2 * S.card < 2^k * R^2 at h
  rw [div_pow,one_pow,div_pow,one_pow,one_div,inv_mul_lt_iff₀ (by positivity)] at h
  rw [pow_add,pow_mul,mul_assoc]
  exact h

theorem approximation {r : ℕ → ℕ} (hl : Hard r) {P : Polynomial ℕ}
    (D : ∀ k, ViewObserver k) (hd : Small D P) (e : ∀ k, LayoutAt r k)
    (η : ℕ → ℝ) (he : ∀ k, 0 ≤ η k)
    (hn : negligible (fun k ↦ ENNReal.ofReal (η k))) :
    negligible (fun k ↦ ENNReal.ofReal
      (abs (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k) -
        |residual (native k) (publicSamples k) (fresh k) (D k) (e k) (cutoff k (η k))|))) := by
  obtain ⟨b,hb,hu⟩ := uniform_menu P 1 hl
  have hm : negligible (fun k ↦ ENNReal.ofReal ((count k:ℝ) * η k)) := by
    refine negligible_of_le ?_ (negligible_polynomial_mul hn rowPolynomial)
    intro k
    rw [rowPolynomial_eval,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hm hb)
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  apply ENNReal.ofReal_le_ofReal
  refine comparison_scaled _ _ _ _ _ ?_ _ _ (he k) (fun l ↦ native_budget hk _ l _)
  intro x T
  exact hu k _ (hd k) (e k) (fun _ ↦ x) (fun _ ↦ T) (fun _ ↦ ⟨0,by simp⟩)

def slack (k : ℕ) := Nat.sqrt k + 1

theorem slack_decay :
    negligible (fun k ↦ ENNReal.ofReal ((1/2:ℝ)^slack k)) := by
  have hs : Filter.Tendsto slack Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop.2 fun b ↦ ?_
    filter_upwards [Filter.eventually_ge_atTop (b^2)] with k hk
    exact (Nat.le_sqrt'.mpr hk).trans (Nat.le_succ _)
  rw [negligible_ofReal_iff (fun k ↦ by positivity)]
  intro p
  have ht := (negligible_ofReal_iff (fun k ↦ by positivity)).mp
    DiscreteGaussianTail.half_pow_negligible (2*p)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (ht.comp hs)
    (fun k ↦ by positivity) (fun k ↦ ?_)
  simp only [Function.comp_apply,pow_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (by exact_mod_cast (Nat.lt_succ_sqrt' k).le) p) (by positivity)

theorem sharp {r : ℕ → ℕ} (hl : Hard r) {P : Polynomial ℕ}
    (D : ∀ k, ViewObserver k) (hd : Small D P) (e : ∀ k, LayoutAt r k) :
    negligible (fun k ↦ ENNReal.ofReal
      (abs (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k) -
        |residual (native k) (publicSamples k) (fresh k) (D k) (e k)
          (cutoff k ((1/2)^slack k))|))) :=
  approximation hl D hd e (fun k ↦ (1/2)^slack k) (fun _ ↦ by positivity) slack_decay

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Column.Profile.Noise
