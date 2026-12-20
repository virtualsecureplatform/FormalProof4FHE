module
public import FormalProof4FHE.TFHE.PBSPhaseSumSmooth
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.PhaseSum
open Double Triple.Dormant
open scoped Classical
variable {X S Y B A : Type} [Fintype X] [Fintype S] [Fintype B] [Fintype A] [AddCommGroup A]

variable (sample : S → X → Y) (state : Y → S) (label : Y → B)
variable (w : Y → A) (L : List (Y → A)) (F : S → A → ℝ)
variable (v : B → A) (r : ℕ) (z : A)

omit [Fintype S] in
theorem kernel (s : S) (u : A → ℝ) :
    walk sample state L (fun _ a => u a) s z =
      ∑ a, weight sample state L s z a * u a := by
  induction L generalizing s z with
  | nil =>
    rw [Finset.sum_eq_single z]
    · simp [weight,walk,finish]
    · exact fun a _ ha => by rw [show weight sample state [] s z a =
        flag (z = a) from rfl,flag_false (Ne.symm ha),zero_mul]
    simp
  | cons a L ih =>
    rw [walk,step]
    simp_rw [ih]
    rw [Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [←Finset.expect_mul]
    rfl

omit [Fintype S] [Fintype A] in
theorem translate (s : S) (u b : A) :
    weight sample state L s (b+z) u = weight sample state L s b (u-z) := by
  induction L generalizing s b with
  | nil => simp only [weight,walk,finish,eq_sub_iff_add_eq]
  | cons a L ih =>
    refine Finset.expect_congr rfl fun x _ => ?_
    change weight sample state L _ (b+z+a (sample s x)) u = _
    rw [add_right_comm,ih]
    rfl
end Circuit.PhaseSum
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
