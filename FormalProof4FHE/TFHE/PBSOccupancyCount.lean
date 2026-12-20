module
public import FormalProof4FHE.TFHE.PBSInspectMonotone
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Occupancy
open Double Triple.Dormant Hybrid
/-! Subprobability masses on finite index sets. -/

section
variable {A B Z : Type} [Fintype A] [Fintype B] [Fintype Z]
  (s : A → Prop) (f : A → Z) (r : B → Prop) (g : B → Z)
  (c : ℝ) (bad : Z → Prop)

/-- Subprobability mass at one observable, without conditioning
on selection. The source may be a product of finite index sets. -/
def mass (z : Z) := 𝔼 a, flag (s a ∧ f a = z)

def risk := 𝔼 a, flag (s a ∧ bad (f a))

omit [Fintype Z] in
theorem nonneg (z : Z) : 0 ≤ mass s f z :=
  Finset.expect_nonneg fun _ _ => flag_nonneg _

theorem separate :
    risk s f bad = ∑ z, mass s f z * flag (bad z) := by
  simp only [risk,mass,Finset.expect_mul,←Finset.expect_sum_comm]
  apply Finset.expect_congr rfl
  intro a _
  rw [Finset.sum_eq_single (f a)]
  · by_cases h : s a
    · simp only [h,true_and,flag_true trivial,one_mul]
    simp only [h,false_and,flag_false (fun h : False => h),zero_mul]
  · intro z _ h
    rw [flag_false (fun h' => h h'.2.symm),zero_mul]
  simp

omit [Fintype Z] in
open Classical in
theorem count (z : Z) :
    mass s f z =
      ((Finset.univ.filter fun a => s a ∧ f a = z).card : ℝ) / Fintype.card A := by
  classical
  rw [mass,Finset.expect_eq_sum_div_card,Finset.card_univ]
  rw [← Finset.sum_boole (R := ℝ) (fun a => s a ∧ f a = z) Finset.univ]
  congr 1
  exact Finset.sum_congr rfl fun a _ => by unfold flag;split <;> simp_all
end

section
variable {A B Z : Type} [Fintype A] [Fintype B] [Fintype Z]
  (s : A → Prop) (f : A → Z) (r : B → Prop) (g : B → Z)
  (c : ℝ) (bad : Z → Prop)

/-- Positive excess on failing observations only. -/
def extra :=
  ∑ z, max (mass s f z - c * mass r g z) 0 * flag (bad z)

/-- The same test ignoring which observations would fail. -/
def overflow := ∑ z, max (mass s f z - c * mass r g z) 0

theorem extra_nonneg : 0 ≤ extra s f r g c bad :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (le_max_right _ _) (flag_nonneg _)

theorem coarse : extra s f r g c bad ≤ overflow s f r g c :=
  Finset.sum_le_sum fun _ _ => mul_le_of_le_one_right (le_max_right _ _)
    ((monoFlag (b := True) fun _ => trivial).trans_eq (flag_true trivial))

theorem lower (hc : 0 ≤ c) : extra s f r g c bad ≤ risk s f bad := by
  rw [separate]
  exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right
    (max_le (sub_le_self _ (mul_nonneg hc (nonneg r g z))) (nonneg s f z)) (flag_nonneg _)

theorem upper : risk s f bad ≤ extra s f r g c bad + c * risk r g bad := by
  rw [separate,separate,extra,Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [←mul_assoc,←add_mul]
  exact mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mp (le_max_left _ _)) (flag_nonneg _)

theorem absent (h : ∀ z, bad z → mass s f z ≤ c * mass r g z) :
    extra s f r g c bad = 0 := by
  refine Finset.sum_eq_zero fun z _ => ?_
  by_cases hz : bad z
  · rw [max_eq_right (sub_nonpos.mpr (h z hz)),zero_mul]
  rw [flag_false hz,mul_zero]
end
end Circuit.Occupancy
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
