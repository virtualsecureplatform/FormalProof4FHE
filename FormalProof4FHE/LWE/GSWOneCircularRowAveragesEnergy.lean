import FormalProof4FHE.LWE.GSWOneCircularRowAveragesProfile

/-! # Exact variance decomposition across all row assignments -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.RowAverages
open BoundedMoment
open LeftoverHash (binarySubsetSum)

/-! ## The joint contribution of all binary assignments -/

section

variable {I G : Type} [Fintype I] [DecidableEq I] [AddCommGroup G] [Fintype G]
local notation "Rows" => I → G
local notation "Key" => I → Bool
local notation "Test" => (I → G) → G → ℝ

noncomputable def centered (D : Test) (A : Rows) (b : G) := D A b - average D

noncomputable def part (D : Test) (s : Key) (w : G) := profile D s w - average D

noncomputable def sumPart (D : Test) (A : Rows) (b : G) :=
  ∑ t, lift t (part D t) A b

noncomputable def energy (D : Test) := ∑ s, 𝔼 w, (part D s w)^2

theorem centered_eq (D : Test) (s : Key) (w : G) :
    profile (centered D) s w = part D s w := by
  simp only [profile,centered,part,Finset.expect_sub_distrib,
    Finset.expect_const Finset.univ_nonempty]

theorem zero (D : Test) (s : Key) : (𝔼 w, part D s w) = 0 := by
  simp only [part,Finset.expect_sub_distrib,whole,Finset.expect_const Finset.univ_nonempty,sub_self]

theorem profile_sum (D : Test) (s : Key) (w : G) :
    profile (sumPart D) s w = part D s w := by
  simp only [profile,sumPart,Finset.expect_sum_comm]
  rw [Finset.sum_eq_single s]
  · exact diagonal s (part D s) w
  · intro t _ ht
    exact (off (Ne.symm ht) (part D t) w).trans (zero D t)
  exact fun h ↦ False.elim (h (Finset.mem_univ _))

theorem sum_inner (D H : Test) (h : ∀ s w, profile H s w = part D s w) :
    inner H (sumPart D) = energy D := by
  simp only [inner,sumPart,Finset.mul_sum,Finset.expect_sum_comm,energy]
  refine Finset.sum_congr rfl fun s _ ↦ (adjoint H s (part D s)).trans ?_
  simp only [h,sq]

theorem residual (D : Test) (s : Key) (w : G) :
    profile (fun A b ↦ centered D A b - sumPart D A b) s w = 0 := by
  change (𝔼 A, (centered D A (w + binarySubsetSum A s) -
    sumPart D A (w + binarySubsetSum A s))) = _
  rw [Finset.expect_sub_distrib]
  exact sub_eq_zero.mpr ((centered_eq D s w).trans (profile_sum D s w).symm)

end

/-! ## An exact variance identity with the unexplained part retained -/

section

variable {I G : Type} [Fintype I] [DecidableEq I] [AddCommGroup G] [Fintype G]
local notation "Rows" => I → G
local notation "Test" => (I → G) → G → ℝ

noncomputable def leftover (D : Test) (A : Rows) (b : G) := centered D A b - sumPart D A b

omit [AddCommGroup G] in
theorem square (D H : Test) :
    inner (fun A b ↦ D A b - H A b) (fun A b ↦ D A b - H A b) =
      inner D D - 2 * inner D H + inner H H := by
  have he (x y : ℝ) : (x-y)*(x-y) = x*x - 2*(x*y) + y*y := by ring
  simp only [inner,he,Finset.expect_add_distrib,Finset.expect_sub_distrib,← Finset.mul_expect]

theorem exact_energy (D : Test) :
    energy D + inner (leftover D) (leftover D) = inner (centered D) (centered D) := by
  have h := square (centered D) (sumPart D)
  rw [sum_inner D _ (centered_eq D),sum_inner D _ (profile_sum D)] at h
  unfold leftover
  rw [h]
  ring

theorem variance (D : Test) :
    inner (centered D) (centered D) = inner D D - average D ^ 2 := by
  have h := square D (fun _ _ ↦ average D)
  unfold centered
  rw [h]
  simp only [inner,Finset.expect_const Finset.univ_nonempty,← Finset.expect_mul,average]
  ring

theorem bound (D : Test) : energy D ≤ inner D D - average D ^ 2 := by
  rw [← variance,← exact_energy]
  refine le_add_of_nonneg_right ?_
  unfold inner
  exact Finset.expect_nonneg fun _ _ ↦ Finset.expect_nonneg fun _ _ ↦ mul_self_nonneg _

theorem quarter (D : Test) (h : ∀ A b, D A b ∈ Set.Icc (0:ℝ) 1) :
    energy D ≤ 1/4 := by
  have he : inner D D ≤ average D :=
    Finset.expect_le_expect fun A _ ↦ Finset.expect_le_expect fun b _ ↦
      mul_le_of_le_one_right (h A b).1 (h A b).2
  exact (bound D).trans (by nlinarith [sq_nonneg (average D - 1/2)])

end

/-! ## The same bound after arbitrary secret-dependent translations and noise -/

section

variable {I G : Type} [Fintype I] [DecidableEq I] [AddCommGroup G] [Fintype G]
local notation "Key" => I → Bool
local notation "Test" => (I → G) → G → ℝ

noncomputable def deviation (D : Test) (s : Key) (P : ProbComp G) (w : G) :=
  expectation P fun y ↦ part D s (w + y)

omit [AddCommGroup G] in
theorem commute (P : ProbComp G) (F : G → G → ℝ) :
    (𝔼 x, expectation P (F x)) = expectation P (fun y ↦ 𝔼 x, F x y) := by
  simp only [expectation,Finset.expect_sum_comm,← Finset.mul_expect]

theorem smooth (D : Test) (s : Key) (P : ProbComp G) :
    (𝔼 w, (deviation D s P w)^2) ≤ 𝔼 w, (part D s w)^2 := by
  refine (Finset.expect_le_expect fun w _ ↦
    Query.jensen P (fun y ↦ part D s (w+y))).trans ?_
  rw [commute]
  have hh (y : G) : (𝔼 w, part D s (w+y)^2) = 𝔼 w, part D s w ^ 2 :=
    Fintype.expect_equiv (Equiv.addRight y) _ _ (fun _ ↦ rfl)
  simp_rw [hh,expectation_const]
  exact le_rfl

theorem uniform_shift (D : Test) (P : (Key) → ProbComp G) :
    (∑ s, 𝔼 w, (deviation D s (P s) w)^2) ≤ energy D :=
  Finset.sum_le_sum fun s _ ↦ smooth D s (P s)

theorem square_mean (D : Test) (P : (Key) → ProbComp G)
    (h : ∀ A b, D A b ∈ Set.Icc (0:ℝ) 1) :
    (𝔼 s, 𝔼 w, (deviation D s (P s) w)^2) ≤ (1/4:ℝ) / 2^Fintype.card I := by
  rw [Fintype.expect_eq_sum_div_card]
  have he : Fintype.card (I → Bool) = 2^Fintype.card I := by simp
  rw [he,Nat.cast_pow,Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right ((uniform_shift D P).trans (quarter D h)) (by positivity)

end

end FormalProof4FHE.LWE.GSWOneCircular.RowAverages
