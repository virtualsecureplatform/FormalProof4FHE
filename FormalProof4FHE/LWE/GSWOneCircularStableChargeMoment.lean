import FormalProof4FHE.LWE.GSWOneCircularPackingDegreeSecurity

/-! # Mixed differences with stable records and uniform moments -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StableCharge
open OracleComp BoundedMoment
open scoped FormalProof4FHE ENNReal
open RareShift (diff step)
open ReverseCube (Extend Indexed interchange ordered)

/-! ## Multiplying a difference by the cost of its direction -/

section
variable {X J : Type} [AddCommGroup X] [Fintype J]
  (d : J → X) (w : J → X → ℝ)
local notation "Fun" => X → ℝ

def Stable (f : Fun) :=
  ∀ i x, (w i x = 1 ∧ w i (x + d i) = 1) ∨
    (f (x + d i) = f x ∧ ∀ j, w j (x + d i) = w j x)

def Valid := ∀ i x, 0 ≤ w i x ∧ w i x ≤ 1

omit [Fintype J] in
theorem constant {f : Fun} (hs : Stable d w f) (c : ℝ) : Stable d w (fun _ ↦ c) := by
  intro i x
  exact (hs i x).imp_right (fun h ↦ ⟨rfl,h.2⟩)

omit [Fintype J] in
theorem multiply {f : Fun} (hs : Stable d w f) (j : J) : Stable d w (f * w j) := by
  intro i x
  exact (hs i x).imp_right (fun h ↦ ⟨by rw [Pi.mul_apply,Pi.mul_apply,h.1,h.2],h.2⟩)

variable [Nonempty J]

theorem first {f : Fun} (hs : Stable d w f) (x : X) :
    diff d f x = 𝔼 i, ((f * w i) x - (f * w i) (x+d i)) := by
  have he (i : J) : (f * w i) x - (f * w i) (x+d i) = f x - f (x+d i) := by
    rcases hs i x with ⟨ha,hb⟩|⟨ha,hb⟩ <;> simp [ha,hb]
  simp only [he,diff,step,Pi.sub_apply,Finset.expect_sub_distrib,
    Finset.expect_const Finset.univ_nonempty]

theorem expand {f : Fun} (hs : Stable d w f) (t : ℕ) (x : X) :
    (diff d)^[t+1] f x =
      𝔼 i, ((diff d)^[t] (f * w i) x - (diff d)^[t] (f * w i) (x+d i)) := by
  induction t generalizing x with
  | zero => exact first d w hs x
  | succ t ih =>
    rw [Function.iterate_succ_apply',diff,Pi.sub_apply,step]
    simp only [ih]
    rw [Finset.expect_comm (f := fun j i ↦
      (diff d)^[t] (f * w i) (x + d j) - (diff d)^[t] (f * w i) (x + d j + d i)),
      ← Finset.expect_sub_distrib]
    refine Finset.expect_congr rfl fun i _ ↦ ?_
    simp only [Function.iterate_succ_apply',diff,Pi.sub_apply,step,Finset.expect_sub_distrib,
      add_right_comm x _ (d i)]
    ring

end

/-! ## The part with a specified nonempty shift -/

section
variable {X J : Type} [AddCommGroup X] [Fintype J]
  (d : J → X) (w : J → X → ℝ)
local notation "Fun" => X → ℝ
variable [Fintype X] [Nonempty J] (R : ProbComp X)
variable {A : ℕ → (X → ℝ) → Prop} {D n t : ℕ} {ε : ℝ}

noncomputable def rate (x : X) := 𝔼 j, w j x

noncomputable def fair (f : Fun) (t : ℕ) := 𝔼 y, f y * rate w y ^ t

noncomputable def main (f : Fun) (t : ℕ) (z : X) :=
  expectation R fun x ↦ f (x+z) * rate w (x+z) ^ t

noncomputable def value (f : Fun) (t : ℕ) (z : X) :=
  expectation R fun x ↦ (diff d)^[t] f (x+z)

noncomputable def cross (f : Fun) (t : ℕ) (z : X) :=
  𝔼 i, value d R (f * w i) t (z + d i)

omit [AddCommGroup X] [Fintype X] [Nonempty J] in
theorem distribute (f : Fun) (t : ℕ) (y : X) :
    (𝔼 i, (f * w i) y * rate w y ^ t) = f y * rate w y ^ (t+1) := by
  rw [← Finset.expect_mul]
  simp only [Pi.mul_apply,← Finset.mul_expect,rate,pow_succ]
  ring

omit [AddCommGroup X] [Nonempty J] in
theorem average (f : Fun) (t : ℕ) :
    (𝔼 i, fair w (f * w i) t) = fair w f (t+1) := by
  unfold fair
  rw [Finset.expect_comm]
  simp only [distribute]

omit [Nonempty J] in
theorem mass (f : Fun) (t : ℕ) (z : X) :
    (𝔼 i, main w R (f * w i) t z) = main w R f (t+1) z := by
  unfold main
  rw [← interchange]
  simp only [distribute]

theorem next_value {f : Fun} (hs : Stable d w f) (t : ℕ) (z : X) :
    value d R f (t+1) z =
      (𝔼 i, value d R (f * w i) t z) - cross d w R f t z := by
  simp only [value,cross,expand d w hs,interchange,SquaredBias.expectation_sub,
    Finset.expect_sub_distrib,add_assoc]

theorem next_cross {f : Fun} (hs : Stable d w f) (t : ℕ) (z : X) :
    cross d w R f (t+1) z =
      𝔼 j, (cross d w R (f * w j) t z - cross d w R (f * w j) t (z + d j)) := by
  unfold cross
  simp only [next_value d w R (multiply d w hs _),cross,← Finset.expect_sub_distrib]
  rw [Finset.expect_comm]
  exact Finset.expect_congr rfl fun j _ ↦ Finset.expect_congr rfl fun i _ ↦
    by rw [mul_right_comm f (w i) (w j),add_right_comm z (d i) (d j)]

end

/-! ## Geometric bounds with only the uniform moments -/

section
variable {X J : Type} [AddCommGroup X] [Fintype J]
  (d : J → X) (w : J → X → ℝ)
local notation "Fun" => X → ℝ
variable [Fintype X] [Nonempty J] (R : ProbComp X)
variable {A : ℕ → (X → ℝ) → Prop} {D n t : ℕ} {ε : ℝ}

omit [Fintype X] [Fintype J] [Nonempty J] in
theorem cost (ha : Extend A w) {f : Fun} (hf : A n f) (i : J) : A (n+1) (f * w i) := by
  simpa only [add_zero,← Pi.mul_def] using ha.2.2 n f hf i 0

variable (ha : Extend A w) (hi : Indexed d R A Unit D ε) (hw : Valid w)
include ha hi hw

theorem base (hn : n ≤ D) {f : Fun} (hf : A n f) (z : X) :
    |cross d w R f 0 z| ≤ fair w f 0 + ε := by
  have he : (𝔼 j, |expectation R (fun x ↦ f (x+z+d j)) - 𝔼 y, f y|) ≤ ε :=
    hi n hn (fun _ ↦ f) (fun _ ↦ hf) (fun _ ↦ ()) z
  simp only [cross,value,Function.iterate_zero_apply,Pi.mul_apply,fair,pow_zero,mul_one]
  refine (Finset.abs_expect_le _ _).trans ?_
  calc
    _ ≤ 𝔼 j, ((𝔼 y, f y) + |expectation R (fun x ↦ f (x+z+d j)) - 𝔼 y, f y|) := by
      refine Finset.expect_le_expect fun j _ ↦ ?_
      rw [abs_of_nonneg (show 0 ≤ expectation R
        (fun x ↦ f (x+(z+d j)) * w j (x+(z+d j))) from
        Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg
          (mul_nonneg (ha.2.1 _ _ hf _).1 (hw _ _).1))]
      refine le_trans ?_ (sub_le_iff_le_add'.mp (le_abs_self _))
      exact ordered R fun x ↦ by
        rw [add_assoc]; exact mul_le_of_le_one_right (ha.2.1 _ _ hf _).1 (hw _ _).2
    _ ≤ _ := by
      rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
      exact add_le_add le_rfl he

theorem bound (hn : n + t ≤ D) {f : Fun} (hf : A n f) (hs : Stable d w f) (z : X) :
    |cross d w R f t z| ≤ 2^t * (fair w f t + ε) := by
  induction t generalizing n f z with
  | zero => simpa only [pow_zero,one_mul] using base d w R ha hi hw hn hf z
  | succ t ih =>
    rw [next_cross d w R hs]
    refine (Finset.abs_expect_le _ _).trans ?_
    calc
      _ ≤ 𝔼 j, (2 * (2^t * (fair w (f * w j) t + ε))) := by
        refine Finset.expect_le_expect fun j _ ↦ ?_
        rw [two_mul]
        exact (abs_sub _ _).trans (add_le_add
          (ih (n := n+1) (by omega) (cost w ha hf j) (multiply d w hs j) z)
          (ih (n := n+1) (by omega) (cost w ha hf j) (multiply d w hs j) (z+d j)))
      _ = _ := by
        rw [← Finset.mul_expect,← Finset.mul_expect,Finset.expect_add_distrib,
          Finset.expect_const Finset.univ_nonempty,average,pow_succ]
        ring

theorem error (hn : n + (t+1) ≤ D) {f : Fun} (hf : A n f) (hs : Stable d w f) (z : X) :
    |value d R f (t+1) z - main w R f (t+1) z| ≤ (2^(t+1)-1) * (fair w f t + ε) := by
  induction t generalizing n f with
  | zero =>
    rw [next_value d w R hs,← mass]
    have he (i : J) : value d R (f * w i) 0 z = main w R (f * w i) 0 z := by
      simp [value,main]
    simp only [he,sub_right_comm _ (cross _ _ _ _ _ _),sub_self,zero_sub,abs_neg]
    norm_num
    exact base d w R ha hi hw (by omega) hf z
  | succ t ih =>
    rw [next_value d w R hs,← mass,sub_right_comm,← Finset.expect_sub_distrib]
    refine (abs_sub _ _).trans (add_le_add
      ((Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun j _ ↦
        ih (n := n+1) (by omega) (cost w ha hf j) (multiply d w hs j)))
      (bound d w R ha hi hw (by omega) hf hs z) |>.trans ?_)
    rw [← Finset.mul_expect,Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,
      average,pow_succ _ (t+1)]
    exact le_of_eq (by ring)

end

end FormalProof4FHE.LWE.GSWOneCircular.StableCharge
