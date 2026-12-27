import FormalProof4FHE.LWE.GSWOneCircularPairBalanceSecurity
import FormalProof4FHE.LWE.GSWOneCircularRecovery

/-! # Independence and phase profiles for arbitrary rows -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.RowAverages
open BoundedMoment
open LeftoverHash (binarySubsetSum)

/-! ## Independent phases for distinct row assignments -/

section

variable {I G : Type} [Fintype I] [DecidableEq I] [AddCommGroup G] [Fintype G]
local notation "Rows" => I → G
local notation "Key" => I → Bool

omit [Fintype G] in
theorem shift (A : Rows) (s : Key) (i : I) (w : G) :
    binarySubsetSum (A + Pi.single i w) s =
      binarySubsetSum A s + (if s i then w else 0) := by
  have he (j : I) :
      (if s j then (A + Pi.single i w : I → G) j else 0) =
      (if s j then A j else 0) + (if j = i then (if s i then w else 0) else 0) := by
    by_cases h : j = i
    · subst j
      cases s i <;> simp
    simp [h,Pi.single_eq_of_ne]
  simp only [binarySubsetSum,he,Finset.sum_add_distrib]
  simp

omit [Fintype G] in
theorem translate {s t : Key} (h : s ≠ t) (z w : G) :
    ∃ B : Rows, ∀ A : Rows,
      z + binarySubsetSum (A+B) s - binarySubsetSum (A+B) t =
        z + binarySubsetSum A s - binarySubsetSum A t + w := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  refine ⟨Pi.single i (if s i then w else -w),fun A ↦ ?_⟩
  rw [shift,shift]
  cases hs : s i <;> cases ht : t i <;> simp [hs,ht] at * <;> abel

theorem independent {s t : Key} (h : s ≠ t) (z : G) (f : G → ℝ) :
    (𝔼 A : Rows, f (z + binarySubsetSum A s - binarySubsetSum A t)) = 𝔼 w, f w := by
  let v := fun A : Rows ↦ z + binarySubsetSum A s - binarySubsetSum A t
  have hx (w : G) : (𝔼 A, f (v A)) = 𝔼 A, f (v A+w) := by
    obtain ⟨B,hB⟩ := translate h z w
    symm
    exact Fintype.expect_equiv (Equiv.addRight B) _ _ (fun A ↦ congrArg f (hB A).symm)
  change (𝔼 A, f (v A)) = _
  rw [← Finset.expect_const (s := (Finset.univ : Finset G)) Finset.univ_nonempty
    (𝔼 A, f (v A))]
  refine (Finset.expect_congr rfl (fun w _ ↦ hx w)).trans ?_
  rw [Finset.expect_comm]
  exact (Finset.expect_congr rfl fun A _ ↦
    Fintype.expect_equiv (Equiv.addLeft (v A)) _ f (fun _ ↦ rfl)).trans
      (Finset.expect_const Finset.univ_nonempty _)

end

/-! ## Projecting a real-valued test onto each hidden phase -/

section

variable {I G : Type} [Fintype I] [DecidableEq I] [AddCommGroup G] [Fintype G]
local notation "Rows" => I → G
local notation "Key" => I → Bool
local notation "Test" => (I → G) → G → ℝ

noncomputable def average (D : Test) := 𝔼 A, 𝔼 b, D A b

noncomputable def profile (D : Test) (s : Key) (w : G) :=
  𝔼 A, D A (w + binarySubsetSum A s)

def lift (s : Key) (f : G → ℝ) (A : Rows) (b : G) :=
  f (b - binarySubsetSum A s)

noncomputable def inner (D E : Test) := 𝔼 A, 𝔼 b, D A b * E A b

theorem whole (D : Test) (s : Key) : (𝔼 w, profile D s w) = average D := by
  unfold profile average
  rw [Finset.expect_comm]
  exact Finset.expect_congr rfl fun A _ ↦
    Fintype.expect_equiv (Equiv.addRight (binarySubsetSum A s)) _ _ (fun _ ↦ rfl)

theorem adjoint (D : Test) (s : Key) (f : G → ℝ) :
    inner D (lift s f) = 𝔼 w, profile D s w * f w := by
  simp only [inner,profile,Finset.expect_mul]
  rw [Finset.expect_comm (f := fun w A ↦ D A (w + binarySubsetSum A s) * f w)]
  symm
  refine Finset.expect_congr rfl fun A _ ↦
    Fintype.expect_equiv (Equiv.addRight (binarySubsetSum A s)) _ _ (fun w ↦ ?_)
  simp only [lift,Equiv.coe_addRight,add_sub_cancel_right]

theorem diagonal (s : Key) (f : G → ℝ) (w : G) :
    profile (lift s f) s w = f w := by
  simp only [profile,lift,add_sub_cancel_right,Finset.expect_const Finset.univ_nonempty]

theorem off {s t : Key} (h : s ≠ t) (f : G → ℝ) (w : G) :
    profile (lift t f) s w = 𝔼 x, f x := independent h w f

end

end FormalProof4FHE.LWE.GSWOneCircular.RowAverages
