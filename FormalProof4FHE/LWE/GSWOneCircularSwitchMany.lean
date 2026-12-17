import FormalProof4FHE.LWE.GSWOneCircularSwitchBall

/-! # Simultaneous Walsh cutoffs on the full stored view -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Ball.Many
open Restriction Prediction Interaction Extrapolate

variable {n d t : ℕ}

def agrees (x z : Bits n) (S : Groups n) : ℝ := monomialAt (diffSet x z) Sᶜ

theorem agrees_eq (x z : Bits n) (S : Groups n) :
    agrees x z S = if ∀ i ∈ S, x i = z i then 1 else 0 := by
  have he : diffSet x z ⊆ Sᶜ ↔ ∀ i ∈ S, x i = z i := by
    simp only [Finset.subset_iff,diffSet,Finset.mem_filter,Finset.mem_univ,true_and,
      Finset.mem_compl]
    exact forall_congr' fun _ ↦ not_imp_not
  simp only [agrees,monomialAt,he]

theorem intersect (x y : Bits n) (S T : Groups n) :
    (∀ z, agrees x z S * agrees y z T = 0) ∨
    ∃ w, ∀ z, agrees x z S * agrees y z T = agrees w z (S ∪ T) := by
  simp only [agrees_eq]
  by_cases h : ∀ i ∈ S, i ∈ T → x i = y i
  · right
    refine ⟨fun i ↦ if i ∈ S then x i else y i, fun z ↦ ?_⟩
    have he : (∀ i ∈ S ∪ T, (if i ∈ S then x i else y i) = z i) ↔
        (∀ i ∈ S, x i = z i) ∧ (∀ i ∈ T, y i = z i) := by
      constructor
      · intro a
        constructor
        · intro i hi
          simpa [hi] using a i (Finset.mem_union_left _ hi)
        · intro i hi
          have v := a i (Finset.mem_union_right _ hi)
          by_cases hs : i ∈ S
          · simpa [hs,h i hs hi] using v
          · simpa [hs] using v
      · rintro ⟨a,b⟩ i hi
        split
        · exact a i ‹_›
        · exact b i ((Finset.mem_union.mp hi).resolve_left ‹_›)
    simp only [he]
    split_ifs <;> simp_all
  · left
    intro z
    split_ifs with a b
    · exact (h fun i hi hj ↦ (a i hi).trans (b i hj).symm).elim
    all_goals simp

noncomputable def total (f : Bits n → ℝ) (x : Bits n) (S : Groups n) :=
  ∑ z, f z * agrees x z S

noncomputable def joint (f : Bits n → ℝ) (x : Bits n) (S : Groups n)
    (y : Bits n) (T : Groups n) :=
  ∑ z, f z * agrees x z S * agrees y z T

theorem joint_bound (f : Bits n → ℝ) (x y : Bits n) (S T : Groups n)
    {b : ℝ} (hb : 0 ≤ b) (h : ∀ w, |total f w (S ∪ T)| ≤ b) :
    |joint f x S y T| ≤ b := by
  unfold joint
  rcases intersect x y S T with h0 | ⟨w,hw⟩
  · simpa [mul_assoc,h0] using hb
  · simpa only [mul_assoc,hw,total] using h w

noncomputable def shrink (t : ℕ) (f : Bits n → ℝ) (y : Bits n) (z : Bits n) :=
  f z * weightAt t (diffSet y z).card

theorem step_eq (f : Bits n → ℝ) (x y : Bits n) (S : Groups n) :
    total f x S - total (shrink t f y) x S = forecast t (blend (joint f x S y)) := by
  have he (r : ℝ) : blend (joint f x S y) r =
      ∑ z, f z * agrees x z S * (1-r)^(diffSet y z).card := by
    simp only [blend,joint,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [← complement_blend (diffSet y z),blend,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
  simp only [total,shrink,weightAt,mul_sub,mul_one,sub_mul,Finset.sum_sub_distrib,
    sub_sub_cancel]
  simp only [forecast,he,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem stable (ht : 2 ≤ t) {a : ℝ} (ha : 0 ≤ a)
    (f : Bits n → ℝ) (hf : ∀ x S, |total f x S| ≤ a) (y x : Bits n) (S : Groups n) :
    |total (shrink t f y) x S| ≤ (1 + (t:ℝ)^8) * a := by
  have he (i : ℕ) : |blend (joint f x S y) (pointAt t i)| ≤ a := by
    have hx := (rate ht (Polynomial.Chebyshev.node (reach t) i)
      Polynomial.Chebyshev.node_mem_Icc).1
    unfold blend
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ T : Groups n, massAt (pointAt t i) T * a := by
        refine Finset.sum_le_sum fun T _ ↦ ?_
        have hp : 0 ≤ massAt (pointAt t i) T := mul_nonneg (pow_nonneg hx.1 _)
          (pow_nonneg (sub_nonneg.mpr hx.2) _)
        rw [abs_mul,abs_of_nonneg hp]
        exact mul_le_mul_of_nonneg_left (joint_bound f x y S T ha fun w ↦ hf w _) hp
      _ = a := by rw [← Finset.sum_mul,sum_mass,one_mul]
  have hs := step_eq (t := t) f x y S
  rw [show total (shrink t f y) x S = total f x S - forecast t (blend (joint f x S y)) by rw [← hs,sub_sub_cancel],add_mul,one_mul]
  refine (abs_sub _ _).trans (add_le_add (hf x S) ?_)
  unfold forecast
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (reach t+1), |lag (reach t) (edgePoint t) i| * a := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [abs_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left (he i) (abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul,edgePoint,total_lag]
      exact mul_le_mul_of_nonneg_right (growth ht) ha

theorem first_step (ht : 2 ≤ t) (hn : n = t^2*(2*d)) {b : ℝ} (hb : 0 ≤ b)
    (f : Bits n → ℝ) (hf : ∀ x S, |total f x S| ≤ 1)
    (hl : ∀ x S, d ≤ S.card → |total f x S| ≤ b) (y x : Bits n) (S : Groups n) :
    |total f x S - total (shrink t f y) x S| ≤ (t:ℝ)^8 * (b + (1/2)^d) := by
  rw [step_eq]
  have he := remainder_l1 (fun _ : Unit ↦ joint f x S y) ht hn
    (fun _ T ↦ joint_bound f x y S T zero_le_one fun w ↦ hf w _) b hb
    (fun T hT ↦ Finset.expect_le Finset.univ_nonempty fun _ _ ↦
      joint_bound f x y S T hb fun w ↦ hl w _ (hT.trans
        (Finset.card_le_card Finset.subset_union_right)))
  simpa only [breakdown,Finset.expect_const,Finset.univ_nonempty] using he

noncomputable def remaining (t : ℕ) (f : Bits n → ℝ) : List (Bits n) → Bits n → ℝ
  | [] => f
  | y :: ys => shrink t (remaining t f ys) y

theorem combined (ht : 2 ≤ t) (hn : n = t^2*(2*d)) {b : ℝ} (hb : 0 ≤ b)
    (f : Bits n → ℝ) (hf : ∀ x S, |total f x S| ≤ 1)
    (hl : ∀ x S, d ≤ S.card → |total f x S| ≤ b)
    (ys : List (Bits n)) (x : Bits n) (S : Groups n) :
    |total f x S - total (remaining t f ys) x S| ≤
      ((1 + (t:ℝ)^8)^ys.length - 1) * (b + (1/2)^d) := by
  induction ys generalizing x S with
  | nil => simp [remaining]
  | cons y ys ih =>
    let g := remaining t f ys
    have hd (p q : Bits n → ℝ) (w : Bits n) (T : Groups n) :
        total (p - q) w T = total p w T - total q w T := by
      simp [total,sub_mul,Finset.sum_sub_distrib]
    have h0 : 0 ≤ ((1 + (t:ℝ)^8)^ys.length - 1) * (b + (1/2)^d) :=
      mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by simp))) (by positivity)
    have hs := stable ht h0 (f - g) (by intro w T; rw [hd]; exact ih w T) y x S
    have he : shrink t (f - g) y = shrink t f y - shrink t g y := by
      funext z
      simp [shrink,sub_mul]
    rw [he,hd] at hs
    rw [remaining,List.length_cons,pow_succ]
    refine (abs_sub_le _ (total (shrink t f y) x S) _).trans ?_
    refine (add_le_add (first_step ht hn hb f hf hl y x S) hs).trans_eq ?_
    ring

theorem outside (f : Bits n → ℝ) (ys : List (Bits n)) (z : Bits n)
    (h : ∃ y ∈ ys, (diffSet y z).card ≤ reach t) : remaining t f ys z = 0 := by
  induction ys with
  | nil => simp at h
  | cons y ys ih =>
    rw [remaining,shrink]
    obtain ⟨w,hw,hz⟩ := h
    rcases List.mem_cons.mp hw with rfl|hm
    · rw [weight_zero hz,mul_zero]
    · rw [ih ⟨w,hm,hz⟩,zero_mul]

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

noncomputable def residual (t : ℕ) (F : Bits n → ℝ) (ys : List (Bits n)) :=
  ∑ z, remaining t (coefficient F) ys z

theorem reduction (ht : 2 ≤ t) (hn : n = t^2*(2*d)) {b : ℝ} (hb : 0 ≤ b)
    (F : Bits n → ℝ) (hf : ∀ x, |F x| ≤ 1)
    (hl : ∀ (e : Fin d ⊕ Fin (n-d) ≃ Fin n) (c : Bits (n-d)),
      (𝔼 u, |F (join e Bool (u,c))|) ≤ b) (ys : List (Bits n)) :
    |F Parity.emptyBits - residual t F ys| ≤
      ((1 + (t:ℝ)^8)^ys.length - 1) * (b + (1/2)^d) := by
  have h (x : Bits n) (S : Groups n) : total (coefficient F) x S = probe F x S :=
    (expansion F x S).symm
  have he := combined ht hn hb (coefficient F)
    (by
      intro x S
      rw [h]
      exact (probe_bound _ _ _).trans (Finset.expect_le Finset.univ_nonempty fun _ _ ↦ hf _))
    (by intro x S hs; rw [h]; exact large _ _ S hs _ hl)
    ys Parity.emptyBits ∅
  rw [h,probe_empty] at he
  simpa [total,agrees_eq,residual] using he

theorem approximation {P : Polynomial ℕ} (hl : Hard cubic)
    (D : ∀ k, ViewObserver k) (hd : Small D P) (ys : ∀ k, List (Bits (dimension k)))
    (m : ℕ) (hm : ∀ k, (ys k).length ≤ m) :
    negligible (fun k ↦ ENNReal.ofReal
      |advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k) -
        abs (residual (k+1) (profile D k) (ys k))|) := by
  obtain ⟨b,hb,hu⟩ := Slice.uniform P hl
  have hsmall : negligible (fun k ↦ ENNReal.ofReal ((1/2)^cubic k)) := by
    refine negligible_of_le ?_ DiscreteGaussianTail.half_pow_negligible
    intro k
    have hc : k ≤ cubic k := (Nat.le_succ k).trans (Nat.le_self_pow (by decide) _)
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one (by norm_num) (by norm_num) hc)
  refine negligible_of_eventuallyLE ?_ (negligible_polynomial_mul
    (negligible_ofReal_add hb hsmall) ((1+(Polynomial.X+1)^8)^m))
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hp (u : Bits (dimension k)) : |profile D k u| ≤ 1 := by
    have h (X : ProbComp Bool) : Pr[= true | X].toReal ≤ 1 :=
      (ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one).trans_eq ENNReal.toReal_one
    unfold profile gap score
    exact abs_sub_le_iff.mpr ⟨(sub_le_self _ ENNReal.toReal_nonneg).trans (h _),
      (sub_le_self _ ENNReal.toReal_nonneg).trans (h _)⟩
  have hb0 := (Finset.expect_nonneg fun _ _ ↦ abs_nonneg _).trans
    (hu k _ (hd k) (Prefix.splitAt (fits k)) (fun _ ↦ false) Parity.emptyBits)
  have he := reduction (t := k+1) (d := cubic k) (by omega) (full_span k)
    hb0 (profile D k) hp (fun e c ↦ hu k _ (hd k) e (fun _ ↦ false) c) (ys k)
  rw [← origin,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  refine ((abs_abs_sub_abs_le _ _).trans he).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simp only [Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_X,
    Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  exact (sub_le_self _ zero_le_one).trans (pow_le_pow_right₀ (by simp; positivity) (hm k))

def ones (n : ℕ) : Bits n := fun _ ↦ true

def countOnes (z : Bits n) := (diffSet Parity.emptyBits z).card

theorem count_compl (z : Bits n) : (diffSet (ones n) z).card = n - countOnes z := by
  have he : diffSet (ones n) z = (diffSet Parity.emptyBits z)ᶜ := by
    ext i
    cases hz : z i <;> simp [diffSet,ones,Parity.emptyBits,hz]
  rw [he,Finset.card_compl,Fintype.card_fin,countOnes]

noncomputable def middle (t : ℕ) (F : Bits n → ℝ) :=
  ∑ z ∈ Finset.univ.filter (fun z : Bits n ↦
      reach t < countOnes z ∧ reach t < n - countOnes z),
    coefficient F z * weightAt t (countOnes z) * weightAt t (n - countOnes z)

theorem middle_eq (t : ℕ) (F : Bits n → ℝ) :
    middle t F = residual t F [ones n,Parity.emptyBits] := by
  unfold middle residual
  rw [Finset.sum_subset (Finset.filter_subset _ _) (by
    intro z hz hn
    simp only [Finset.mem_filter,hz,true_and] at hn
    by_cases ha : countOnes z ≤ reach t
    · rw [weight_zero ha,mul_zero,zero_mul]
    · rw [weight_zero (show n - countOnes z ≤ reach t from
        le_of_not_gt fun h ↦ hn ⟨lt_of_not_ge ha,h⟩),mul_zero])]
  simp only [remaining,shrink,count_compl,countOnes]

theorem middle_approximation {P : Polynomial ℕ} (hl : Hard cubic)
    (D : ∀ k, ViewObserver k) (hd : Small D P) :
    negligible (fun k ↦ ENNReal.ofReal
      |advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k) -
        abs (middle (k+1) (profile D k))|) := by
  simp only [middle_eq]
  exact approximation hl D hd (fun k ↦ [ones (dimension k),Parity.emptyBits]) 2
    (fun _ ↦ le_rfl)

def opposite (n : ℕ) : Equiv.Perm (Bits n) where
  toFun u i := !(u i)
  invFun u i := !(u i)
  left_inv u := by funext i; simp
  right_inv u := by funext i; simp

theorem walsh_opposite (z u : Bits n) : Parity.walsh z (opposite n u) =
    (-1 : ℤ)^countOnes z * Parity.walsh z u := by
  have h : (-1 : ℤ)^countOnes z = ∏ i, Parity.bitSign (z i) := by
    unfold countOnes diffSet
    rw [← Finset.prod_const, Finset.prod_filter]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    cases z i <;> simp [Parity.emptyBits,Parity.bitSign]
  rw [h,Parity.walsh,Parity.walsh,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  change Parity.bitSign (z i && !(u i)) = _
  cases z i <;> cases u i <;> norm_num [Parity.bitSign]

theorem odd_vanish (D : ∀ k, ViewObserver k) (k : ℕ) (z : Bits (dimension k))
    (hz : ¬ Even (countOnes z)) : coefficient (profile D k) z = 0 := by
  have hs (u : Bits (dimension k)) : profile D k (opposite _ u) = profile D k u := by
    have he : toggle (fun _ ↦ false) (opposite _ u) = toggle (fun _ ↦ false) u := by
      funext p
      have hb (a b : Bool) : xor (!a) (!b) = xor a b := by cases a <;> cases b <;> rfl
      simp [toggle,opposite,hb]
    rw [profile,gap,gap,he]
  have hneg : (-1 : ℤ)^countOnes z = -1 := (Nat.not_even_iff_odd.mp hz).neg_one_pow
  let f := fun u ↦ (Parity.walsh z u : ℝ) * profile D k u
  have h : (𝔼 u, -f u) = 𝔼 u, f u := by
    refine Fintype.expect_equiv (opposite _) _ _ fun u ↦ ?_
    simp [f,walsh_opposite,hneg,hs]
  rw [Finset.expect_neg_distrib] at h
  change (𝔼 u, f u) = 0
  linarith

noncomputable def evenMiddle (t : ℕ) (F : Bits n → ℝ) :=
  ∑ z ∈ (Finset.univ.filter (fun z : Bits n ↦
      reach t < countOnes z ∧ reach t < n - countOnes z)).filter (fun z ↦ Even (countOnes z)),
    coefficient F z * weightAt t (countOnes z) * weightAt t (n - countOnes z)

theorem even_approximation {P : Polynomial ℕ} (hl : Hard cubic)
    (D : ∀ k, ViewObserver k) (hd : Small D P) :
    negligible (fun k ↦ ENNReal.ofReal
      |advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k) -
        abs (evenMiddle (k+1) (profile D k))|) := by
  have he (k : ℕ) : evenMiddle (k+1) (profile D k) = middle (k+1) (profile D k) := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun z hz hn ↦ ?_
    rw [odd_vanish D k z (fun h ↦ hn (Finset.mem_filter.mpr ⟨hz,h⟩)),zero_mul,zero_mul]
  simp only [he]
  exact middle_approximation hl D hd

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Ball.Many
