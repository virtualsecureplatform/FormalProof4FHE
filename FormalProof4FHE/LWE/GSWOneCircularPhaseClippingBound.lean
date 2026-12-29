import FormalProof4FHE.LWE.GSWOneCircularMaskBlocksSecurity

/-! # Clipping against a family of real tests -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PhaseClipping

/-! ## A bounded scalar approximation and its potential -/

section

noncomputable def clip (d p : ℝ) := max (-1) (min 1 (p/d))

noncomputable def gain (d p z : ℝ) := p*z - d*z^2/2

noncomputable def price (d p : ℝ) := gain d p (clip d p)

theorem unit (d p : ℝ) : |clip d p| ≤ 1 := by
  rw [abs_le]
  exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

variable {d : ℝ} (hd : 0 < d)

include hd in
theorem normal (p z : ℝ) (hz : |z| ≤ 1) :
    (p - d * clip d p) * (z - clip d p) ≤ 0 := by
  obtain ⟨hl,hu⟩ := abs_le.mp hz
  unfold clip
  by_cases h : p/d ≤ -1
  · rw [max_eq_left ((min_le_right _ _).trans h)]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [(div_le_iff₀ hd).mp h]) (by linarith)
  by_cases h' : 1 ≤ p/d
  · rw [min_eq_left h', max_eq_right (by norm_num : (-1:ℝ) ≤ 1)]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith [(le_div_iff₀ hd).mp h']) (by linarith)
  rw [min_eq_right (le_of_not_ge h'),max_eq_right (le_of_not_ge h),
    mul_div_cancel₀ _ hd.ne',sub_self,zero_mul]

include hd in
theorem maximum (p z : ℝ) (hz : |z| ≤ 1) :
    gain d p z + d*(z-clip d p)^2/2 ≤ price d p := by
  unfold price gain
  nlinarith only [normal hd p z hz]

include hd in
theorem floor_bound (p : ℝ) : |p| - d/2 ≤ price d p := by
  by_cases hp : 0 ≤ p
  · rw [abs_of_nonneg hp]
    have hm := maximum hd p 1 (by simp)
    unfold gain at hm
    nlinarith [mul_nonneg hd.le (sq_nonneg (1 - clip d p))]
  rw [abs_of_neg (lt_of_not_ge hp)]
  have hm := maximum hd p (-1) (by simp)
  unfold gain at hm
  nlinarith [mul_nonneg hd.le (sq_nonneg (-1 - clip d p))]

include hd in
theorem smooth (p w : ℝ) (hw : |w| ≤ 5) :
    d * (price d (p+w) - price d p - clip d p*w) ≤ 13 := by
  have h := mul_le_mul_of_nonneg_left (maximum hd p _ (unit d (p+w))) hd.le
  have hs : w^2 ≤ 25 := by nlinarith [(abs_le.mp hw).1,(abs_le.mp hw).2]
  unfold price gain at h ⊢
  nlinarith only [h,hs,sq_nonneg (d*(clip d (p+w) - clip d p) - w)]

theorem zero (d : ℝ) : price d 0 = 0 := by simp [price,gain,clip]

end

/-! ## A finite list of tests certifies failure to approximate -/

section
variable {I J : Type} [Fintype I] [Nonempty I]

noncomputable def work (d : ℝ) (v p : I → ℝ) :=
  𝔼 i, (p i * v i - price d (p i))

noncomputable def test (w : J → I → ℝ) (c : Bool × J) (i : I) : ℝ :=
  if c.1 then w c.2 i else -(w c.2 i)

noncomputable def plan (w : J → I → ℝ) {m : ℕ} (r : Fin m → Bool × J) (i : I) :=
  ∑ j, test w (r j) i

def Matches (d : ℝ) (w : J → I → ℝ) (v b : I → ℝ) :=
  (∀ i, |b i| ≤ 1) ∧ ∀ j, d * |𝔼 i, (v i - b i)*w j i| ≤ 14

omit [Fintype I] [Nonempty I] in
theorem bound {w : J → I → ℝ} (hw : ∀ j i, |w j i| ≤ 5) (c : Bool × J) (i : I) :
    |test w c i| ≤ 5 := by
  unfold test
  split <;> simpa using hw c.2 i

omit [Fintype I] [Nonempty I] in
theorem length_bound {w : J → I → ℝ} (hw : ∀ j i, |w j i| ≤ 5)
    {m : ℕ} (r : Fin m → Bool × J) (i : I) :
    |plan w r i| ≤ m * (5:ℝ) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ bound hw (r j) i)

variable {d : ℝ} {v : I → ℝ} {w : J → I → ℝ}
    (hd : 0 < d) (hw : ∀ j i, |w j i| ≤ 5)
    (hn : ¬∃ b, Matches d w v b)

omit [Nonempty I] in
include hn in
theorem witness (p : I → ℝ) :
    ∃ c, 14 < d * 𝔼 i, (v i - clip d (p i)) * test w c i := by
  have h : ¬ ∀ j, d * |𝔼 i, (v i - clip d (p i)) * w j i| ≤ 14 :=
    fun hu ↦ hn ⟨_,fun i ↦ unit d (p i),hu⟩
  obtain ⟨j,hj⟩ := not_forall.mp h
  replace hj := lt_of_not_ge hj
  by_cases hs : 0 ≤ 𝔼 i, (v i - clip d (p i)) * w j i
  · rw [abs_of_nonneg hs] at hj
    exact ⟨(true,j),hj⟩
  rw [abs_of_neg (lt_of_not_ge hs)] at hj
  refine ⟨(false,j),?_⟩
  simpa only [test, Bool.false_eq_true, ite_false, mul_neg, Finset.expect_neg_distrib] using hj

include hd hw hn in
theorem increase (p : I → ℝ) :
    ∃ c, d * work d v p + 1 ≤ d * work d v (p + test w c) := by
  obtain ⟨c,hc⟩ := witness hn p
  refine ⟨c,?_⟩
  have he := Finset.expect_le Finset.univ_nonempty
    (fun i _ ↦ smooth hd (p i) (test w c i) (bound hw c i))
  simp only [← Finset.mul_expect,Finset.expect_sub_distrib] at he
  simp only [sub_mul,Finset.expect_sub_distrib] at hc
  simp only [work,Pi.add_apply,add_mul,Finset.expect_sub_distrib,Finset.expect_add_distrib]
  simp_rw [mul_comm (test w c _) (v _)]
  linarith only [hc,he]

include hd hw hn in
theorem accumulate (m : ℕ) : ∃ r : Fin m → Bool × J, (m:ℝ) ≤ d * work d v (plan w r) := by
  induction m with
  | zero =>
    refine ⟨Fin.elim0,?_⟩
    simp [work,plan,zero]
  | succ m ih =>
    obtain ⟨r,hr⟩ := ih
    obtain ⟨c,hc⟩ := increase hd hw hn (plan w r)
    refine ⟨Fin.cons c r,?_⟩
    have he : plan w (Fin.cons c r) = plan w r + test w c := by
      funext i
      simp [plan,Fin.sum_univ_succ,add_comm]
    rw [he,Nat.cast_succ]
    exact (add_le_add_left hr 1).trans hc

include hw in
theorem approximate (D : ℕ) (hD : 0 < D)
    (hc : ∀ r : Fin (D^2) → Bool × J,
      (𝔼 i, (plan w r i * v i - |plan w r i|)) ≤ D / (4:ℝ)) :
    ∃ b, Matches (D:ℝ) w v b := by
  have hd : 0 < (D:ℝ) := by exact_mod_cast hD
  by_contra ha
  obtain ⟨r,hr⟩ := accumulate hd hw ha (D^2)
  have hi : work D v (plan w r) ≤ D/4 + (D:ℝ)/2 := by
    refine le_trans ?_ (add_le_add_left (hc r) _)
    rw [← Finset.expect_const (ι := I) Finset.univ_nonempty ((D:ℝ)/2),
      ← Finset.expect_add_distrib]
    refine Finset.expect_le_expect fun i _ ↦ ?_
    linarith only [floor_bound hd (plan w r i)]
  rw [Nat.cast_pow] at hr
  nlinarith only [hr,mul_le_mul_of_nonneg_left hi hd.le,sq_pos_of_pos hd]

end

end FormalProof4FHE.LWE.GSWOneCircular.PhaseClipping
