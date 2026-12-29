import FormalProof4FHE.LWE.GSWOneCircularPhaseVerticesSecurity

/-! # Clipping at prescribed radii with complex correlation tests -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.DiscClip
open scoped ComplexConjugate

/-! ## A complex approximation with a radius chosen at each entry -/

section

noncomputable def dot (p z : ℂ) : ℝ := (z * conj p).re

theorem flip (p z : ℂ) : dot p z = dot z p := by
  simp [dot,Complex.mul_re,mul_comm]

theorem sub (p z u : ℂ) : dot p (z-u) = dot p z - dot p u := by simp [dot,sub_mul]

theorem add (p w z : ℂ) : dot (p+w) z = dot p z + dot w z := by simp [dot,mul_add]

theorem smul (r : ℝ) (p z : ℂ) : dot (r • p) z = r * dot p z := by
  simp [dot,Complex.real_smul,Complex.mul_re,Complex.mul_im]
  ring

theorem self (p : ℂ) : dot p p = ‖p‖^2 := by simp [dot,Complex.mul_conj,Complex.sq_norm]

theorem upper (p z : ℂ) : dot p z ≤ ‖p‖ * ‖z‖ := by
  refine (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans ?_)
  simp [mul_comm]

theorem dist (z u : ℂ) : ‖z-u‖^2 = ‖z‖^2 + ‖u‖^2 - 2*dot u z := by
  rw [Complex.sq_norm,Complex.sq_norm,Complex.sq_norm,Complex.normSq_sub]
  rfl

noncomputable def clip (d r : ℝ) (p : ℂ) :=
  if ‖p‖ ≤ d*r then (1/d:ℝ) • p else (r/‖p‖) • p

noncomputable def gain (d : ℝ) (p z : ℂ) := dot p z - d*‖z‖^2/2

noncomputable def price (d r : ℝ) (p : ℂ) := gain d p (clip d r p)

variable {d r : ℝ} (hd : 0 < d) (hr : 0 ≤ r)

include hd hr in
theorem unit (p : ℂ) : ‖clip d r p‖ ≤ r := by
  unfold clip
  split
  · rename_i hp
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),one_div,inv_mul_eq_div,
      div_le_iff₀ hd,mul_comm r]
    exact hp
  rename_i hp
  have h : 0 < ‖p‖ := (mul_nonneg hd.le hr).trans_lt (lt_of_not_ge hp)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),div_mul_cancel₀ _ h.ne']

include hd hr in
theorem normal (p z : ℂ) (hz : ‖z‖ ≤ r) :
    dot p (z - clip d r p) ≤ d * dot (clip d r p) (z - clip d r p) := by
  unfold clip
  split
  · rw [smul,← mul_assoc,mul_one_div,div_self hd.ne',one_mul]
  rename_i hp
  have h : 0 < ‖p‖ := (mul_nonneg hd.le hr).trans_lt (lt_of_not_ge hp)
  have h₁ : d * (r/‖p‖) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ h,one_mul]
    exact (lt_of_not_ge hp).le
  have h₂ : dot p (z - (r/‖p‖) • p) ≤ 0 := by
    rw [sub,flip p (_ • p),smul,self,pow_two,← mul_assoc,div_mul_cancel₀ _ h.ne',mul_comm r]
    exact sub_nonpos.mpr ((upper _ _).trans (mul_le_mul_of_nonneg_left hz h.le))
  rw [smul,← mul_assoc]
  simpa using mul_le_mul_of_nonpos_right h₁ h₂

include hd hr in
theorem maximum (p z : ℂ) (hz : ‖z‖ ≤ r) :
    gain d p z + d*‖z-clip d r p‖^2/2 ≤ price d r p := by
  have h := normal hd hr p z hz
  rw [sub,sub,self] at h
  unfold price gain
  rw [dist]
  linarith only [h]

include hd hr in
theorem floor_bound (hu : r ≤ 1) (p : ℂ) : r*‖p‖ - d/2 ≤ price d r p := by
  by_cases hp : p = 0
  · simp [hp,price,gain,clip,dot,mul_nonneg hd.le hr]
    positivity
  have h := norm_pos_iff.mpr hp
  let z := (r/‖p‖) • p
  have hn : ‖z‖ = r := by
    dsimp only [z]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),div_mul_cancel₀ _ h.ne']
  have he : dot p z = r*‖p‖ := by
    dsimp only [z]
    rw [flip,smul,self,pow_two,← mul_assoc,div_mul_cancel₀ _ h.ne']
  have hm := maximum hd hr p z hn.le
  rw [gain,he,hn] at hm
  nlinarith only [hm,mul_nonneg hd.le (sq_nonneg ‖z-clip d r p‖),
    mul_le_mul_of_nonneg_left (pow_le_one₀ hr hu (n:=2)) hd.le]

include hd hr in
theorem smooth (p w : ℂ) (hw : ‖w‖ ≤ 2) :
    d * (price d r (p+w) - price d r p - dot w (clip d r p)) ≤ 2 := by
  let b := clip d r p
  let c := clip d r (p+w)
  have h := mul_le_mul_of_nonneg_left (maximum hd hr p _ (unit hd hr (p+w))) hd.le
  have he := mul_le_mul_of_nonneg_left (upper w (c-b)) hd.le
  rw [sub] at he
  have hs : ‖w‖^2 ≤ 4 := by nlinarith [norm_nonneg w]
  unfold price gain at h ⊢
  rw [add]
  change d * (dot p c + dot w c - d * ‖c‖^2 / 2 -
    (dot p b - d * ‖b‖^2 / 2) - dot w b) ≤ 2
  change d * (dot p c - d * ‖c‖^2 / 2 + d * ‖c-b‖^2 / 2) ≤
    d * (dot p b - d * ‖b‖^2 / 2) at h
  linarith only [h,he,hs,sq_nonneg (d*‖c-b‖ - ‖w‖)]

theorem zero (d r : ℝ) : price d r 0 = 0 := by simp [price,gain,clip,dot]

end

/-! ## Testing the fit with complex vectors -/

section
open PhaseClipping (part cross)

variable {I J : Type} [Fintype I] [Nonempty I]
local notation "Choice" => Bool × Bool × J

noncomputable def work (d : ℝ) (r : I → ℝ) (v p : I → ℂ) :=
  𝔼 i, (dot (p i) (v i) - price d (r i) (p i))

noncomputable def tilt (w : J → I → ℂ) (c : Bool × J) (i : I) : ℂ :=
  if c.1 then w c.2 i else Complex.I * w c.2 i

noncomputable def test (w : J → I → ℂ) (c : Choice) (i : I) : ℂ :=
  if c.1 then tilt w c.2 i else -(tilt w c.2 i)

noncomputable def plan (w : J → I → ℂ) {m : ℕ} (s : Fin m → Choice) (i : I) :=
  ∑ j, test w (s j) i

def Matches (d : ℝ) (r : I → ℝ) (w : J → I → ℂ) (v b : I → ℂ) :=
  (∀ i, ‖b i‖ ≤ r i) ∧ ∀ j, d * ‖cross (v-b) (w j)‖ ≤ 14

omit [Fintype I] [Nonempty I] in
theorem bound {w : J → I → ℂ} (hw : ∀ j i, ‖w j i‖ ≤ 2) (c : Choice) (i : I) :
    ‖test w c i‖ ≤ 2 := by
  unfold test tilt
  split_ifs <;> simpa using hw c.2.2 i

omit [Fintype I] [Nonempty I] in
theorem length_bound {w : J → I → ℂ} (hw : ∀ j i, ‖w j i‖ ≤ 2)
    {m : ℕ} (s : Fin m → Choice) (i : I) :
    ‖plan w s i‖ ≤ m * (2:ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ bound hw (s j) i)

omit [Nonempty I] in
theorem read (v : I → ℂ) (w : J → I → ℂ) (l : Bool) (j : J) :
    part l (cross v (w j)) = 𝔼 i, dot (tilt w (l,j) i) (v i) := by
  cases l
  · simp [part,cross,Complex.im_expect,tilt,dot,Complex.mul_re,Complex.mul_im]
    exact Finset.expect_congr rfl fun _ _ ↦ by ring
  · simp [part,cross,Complex.re_expect,tilt,dot]

variable {d : ℝ} {r : I → ℝ} {v : I → ℂ} {w : J → I → ℂ}
    (hd : 0 < d) (hr : ∀ i, 0 ≤ r i) (hw : ∀ j i, ‖w j i‖ ≤ 2)
    (hn : ¬∃ b, Matches d r w v b)

omit [Nonempty I] in
include hd hr hn in
theorem witness (p : I → ℂ) :
    ∃ c, 7 < d * 𝔼 i, dot (test w c i) (v i - clip d (r i) (p i)) := by
  let b := fun i ↦ clip d (r i) (p i)
  have h : ¬ ∀ j, d * ‖cross (v-b) (w j)‖ ≤ 14 :=
    fun hu ↦ hn ⟨b,fun i ↦ unit hd (hr i) (p i),hu⟩
  obtain ⟨j,hj⟩ := not_forall.mp h
  have he : ¬∀ l, d * |part l (cross (v-b) (w j))| ≤ 7 := by
    intro H
    refine hj ((mul_le_mul_of_nonneg_left (Complex.norm_le_abs_re_add_abs_im _) hd.le).trans ?_)
    rw [mul_add]
    exact (add_le_add (H true) (H false)).trans (by norm_num)
  obtain ⟨l,hl⟩ := not_forall.mp he
  replace hl := lt_of_not_ge hl
  rw [read] at hl
  by_cases hs : 0 ≤ 𝔼 i, dot (tilt w (l,j) i) ((v-b) i)
  · rw [abs_of_nonneg hs] at hl
    exact ⟨(true,l,j),hl⟩
  rw [abs_of_neg (lt_of_not_ge hs)] at hl
  refine ⟨(false,l,j),?_⟩
  simpa only [test,Bool.false_eq_true,ite_false,dot,map_neg,mul_neg,Complex.neg_re,
    Finset.expect_neg_distrib,Pi.sub_apply,b] using hl

include hd hr hw hn in
theorem increase (p : I → ℂ) :
    ∃ c, d * work d r v p + 1 ≤ d * work d r v (p + test w c) := by
  obtain ⟨c,hc⟩ := witness hd hr hn p
  refine ⟨c,?_⟩
  have he := Finset.expect_le Finset.univ_nonempty
    (fun i _ ↦ smooth hd (hr i) (p i) (test w c i) (bound hw c i))
  simp only [← Finset.mul_expect,Finset.expect_sub_distrib] at he
  simp only [sub,Finset.expect_sub_distrib] at hc
  simp only [work,Pi.add_apply,add,Finset.expect_sub_distrib,Finset.expect_add_distrib]
  linarith only [hc,he]

include hd hr hw hn in
theorem accumulate (m : ℕ) : ∃ s : Fin m → Choice, (m:ℝ) ≤ d * work d r v (plan w s) := by
  induction m with
  | zero =>
    refine ⟨Fin.elim0,?_⟩
    simp [work,plan,zero,dot]
  | succ m ih =>
    obtain ⟨s,hs⟩ := ih
    obtain ⟨c,hc⟩ := increase hd hr hw hn (plan w s)
    refine ⟨Fin.cons c s,?_⟩
    have he : plan w (Fin.cons c s) = plan w s + test w c := by
      funext i
      simp [plan,Fin.sum_univ_succ,add_comm]
    rw [he,Nat.cast_succ]
    exact (add_le_add_left hs 1).trans hc

include hr hw in
theorem approximate (D : ℕ) (hD : 0 < D) (hu : ∀ i, r i ≤ 1)
    (hc : ∀ s : Fin (D^2) → Choice,
      (𝔼 i, (dot (plan w s i) (v i) - r i * ‖plan w s i‖)) ≤ D / (4:ℝ)) :
    ∃ b, Matches (D:ℝ) r w v b := by
  have hd : 0 < (D:ℝ) := by exact_mod_cast hD
  by_contra ha
  obtain ⟨s,hs⟩ := accumulate hd hr hw ha (D^2)
  have hi : work D r v (plan w s) ≤ D/4 + (D:ℝ)/2 := by
    refine le_trans ?_ (add_le_add_left (hc s) _)
    rw [← Finset.expect_const (ι := I) Finset.univ_nonempty ((D:ℝ)/2),
      ← Finset.expect_add_distrib]
    refine Finset.expect_le_expect fun i _ ↦ ?_
    linarith only [floor_bound hd (hr i) (hu i) (plan w s i)]
  rw [Nat.cast_pow] at hs
  nlinarith only [hs,mul_le_mul_of_nonneg_left hi hd.le,sq_pos_of_pos hd]

end

end FormalProof4FHE.LWE.GSWOneCircular.DiscClip
