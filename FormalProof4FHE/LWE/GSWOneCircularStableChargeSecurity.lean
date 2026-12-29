import FormalProof4FHE.LWE.GSWOneCircularStableChargeMoment

/-! # The real moment from the constant reader -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StableCharge
open OracleComp BoundedMoment
open scoped FormalProof4FHE ENNReal
open RareShift (diff step)
open ReverseCube (Extend Indexed profile ordered)

/-! ## The constant reader charges the real input by its uniform moment -/

section
variable {X J : Type} [AddCommGroup X] [Fintype J]
  (d : J → X) (w : J → X → ℝ)
local notation "Fun" => X → ℝ
variable [Fintype X] [Nonempty J] (R : ProbComp X)
variable {A : ℕ → (X → ℝ) → Prop} {D n t : ℕ} {ε : ℝ}

omit [Fintype X] [AddCommGroup X] [Nonempty J] in
theorem positive (hw : Valid w) (x : X) : 0 ≤ rate w x :=
  Finset.expect_nonneg fun _ _ ↦ (hw _ _).1

omit [Fintype X] in
theorem flat (t : ℕ) : (diff d)^[t+1] (fun _ ↦ (1:ℝ)) = 0 := by
  induction t with
  | zero =>
    funext x
    simp [diff,step]
  | succ t ih =>
    rw [Function.iterate_succ_apply',ih]
    funext x
    simp [diff,step]

omit [AddCommGroup X] [Nonempty J] in
theorem dominate (hw : Valid w) {f : Fun} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (t : ℕ) :
    fair w f t ≤ fair w (fun _ ↦ 1) t :=
  Finset.expect_le_expect fun y _ ↦ mul_le_mul_of_nonneg_right (hf y).2
    (pow_nonneg (positive w hw y) _)

omit [Nonempty J] in
theorem principal (hw : Valid w) {f : Fun} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (t : ℕ) (z : X) : |main w R f t z| ≤ main w R (fun _ ↦ 1) t z := by
  have h : 0 ≤ main w R f t z :=
    Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg
      (mul_nonneg (hf _).1 (pow_nonneg (positive w hw _) _))
  rw [abs_of_nonneg h]
  exact ordered R fun x ↦ mul_le_mul_of_nonneg_right (hf _).2
    (pow_nonneg (positive w hw _) _)

variable (ha : Extend A w) (hi : Indexed d R A Unit D ε) (hw : Valid w)
include ha hi hw

theorem pay (hn : t+1 ≤ D) {f : Fun} (hf : A 0 f) (hs : Stable d w f) (z : X) :
    |value d R f (t+1) z| ≤ 2 * ((2^(t+1)-1) * (fair w (fun _ ↦ 1) t + ε)) := by
  have hu := error d w R ha hi hw (n := 0) (t := t) (by omega) ha.1 (constant d w hs 1) z
  rw [value,flat] at hu
  simp only [Pi.zero_apply,show expectation R (fun _ ↦ (0:ℝ)) = 0 by simp [expectation],
    zero_sub,abs_neg] at hu
  have hh := ha.2.1 _ _ hf
  rw [two_mul]
  refine (sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub _ (main w R f (t+1) z))).trans
    (add_le_add ?_ ((principal w R hw hh _ _).trans ((le_abs_self _).trans hu)))
  refine (error d w R ha hi hw (by omega) hf hs z).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add (dominate w hw hh _) le_rfl)
    (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))

theorem comparison {f : Fun} (hf : A 0 f) (hs : Stable d w f) (hn : t+1 ≤ D) :
    |expectation R f - 𝔼 y, f y| ≤ (2^(t+1)-1) * (2 * fair w (fun _ ↦ 1) t + 3 * ε) := by
  let c := 𝔼 y, f y
  have hh : LocalChanges.Bound d (t+1)
      (2 * ((2^(t+1)-1) * (fair w (fun _ ↦ 1) t + ε))) (profile R f c) := by
    intro z
    rw [ReverseCube.iterate d R f c z (by omega : 1 ≤ t+1)]
    exact pay d w R ha hi hw hn hf hs z
  have he := LocalChanges.estimate d hh (ReverseCube.simple d R hi hf) 0
  simp only [profile,add_zero,c] at he
  exact he.trans_eq (by ring)

end

/-! ## A uniform threshold for the mean charge -/

section
variable {X J : Type} [AddCommGroup X] [Fintype J]
  (d : J → X) (w : J → X → ℝ)
local notation "Fun" => X → ℝ
variable [Fintype X] [Nonempty J] (R : ProbComp X)
variable {A : ℕ → (X → ℝ) → Prop} {D n t : ℕ} {ε : ℝ}

noncomputable def rare (q : ℝ) := 𝔼 y, if q < rate w y then (1:ℝ) else 0

omit [AddCommGroup X] [Nonempty J] in
theorem rare_nonneg (q : ℝ) : 0 ≤ rare w q :=
  Finset.expect_nonneg fun _ _ ↦ by split <;> norm_num

theorem moment (hw : Valid w) {q : ℝ} (hq : 0 ≤ q) (t : ℕ) :
    fair w (fun _ ↦ 1) t ≤ q^t + rare w q := by
  rw [fair,rare,← Finset.expect_const (ι := X) Finset.univ_nonempty (q^t),
    ← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun y _ ↦ ?_
  rw [one_mul]
  split
  · have ha : rate w y ≤ 1 := Finset.expect_le Finset.univ_nonempty fun _ _ ↦ (hw _ _).2
    exact (pow_le_one₀ (positive w hw y) ha).trans (le_add_of_nonneg_left (pow_nonneg hq _))
  next h =>
    rw [add_zero]
    exact pow_le_pow_left₀ (positive w hw y) (le_of_not_gt h) _

theorem threshold (ha : Extend A w) (hi : Indexed d R A Unit D ε) (hw : Valid w)
    {f : Fun} (hf : A 0 f) (hs : Stable d w f) (hn : t+1 ≤ D) {q : ℝ} (hq : 0 ≤ q)
    {ρ : ℝ} (hr : rare w q ≤ ρ) (he : 0 ≤ ε) :
    |expectation R f - 𝔼 y, f y| ≤
      4 * (2*q)^t + 2^(t+1) * (2*ρ + 3*ε) := by
  refine (comparison d w R ha hi hw hf hs hn).trans ?_
  have hp : 0 ≤ ρ := (rare_nonneg w _).trans hr
  have hm := (moment w hw hq t).trans (add_le_add le_rfl hr)
  calc
    _ ≤ (2^(t+1)-1) * (2 * (q^t + ρ) + 3 * ε) :=
      mul_le_mul_of_nonneg_left (by gcongr) (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))
    _ ≤ 2^(t+1) * (2 * (q^t + ρ) + 3 * ε) :=
      mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (by positivity)
    _ = _ := by rw [mul_pow,pow_succ]; ring

end

end FormalProof4FHE.LWE.GSWOneCircular.StableCharge
