module
public import FormalProof4FHE.TFHE.PBSPhaseSumWalk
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

variable {K e : ℝ}

def control (v : B → A) (r : ℕ) (F : S → A → ℝ) (K : ℝ) :=
  ∀ s z, power v r (F s) z ≤ K

def regular (e : ℝ) := ∀ s, Pair.energy (fun x => label (sample s x)) ≤ e

omit [Fintype S] [Fintype A] in
theorem skip [Nonempty X] (hc : control v r F K) :
    control v r (step sample state w F) K := by
  intro s z
  refine (Finset.sum_le_sum (s := Finset.univ) fun t _ =>
    Smooth.square fun x => F (state (sample s x)) (z+displacement v r t+w (sample s x))).trans ?_
  rw [←Finset.expect_sum_comm]
  refine Finset.expect_le Finset.univ_nonempty fun x _ => ?_
  simp_rw [add_right_comm z _ (w (sample s x))]
  exact hc _ _

omit [Fintype A] in
theorem collect (hr : regular sample label e) (he : 0 ≤ e) (hc : control v (r+1) F K) :
    control v r (step sample state (v ∘ label) F) (e * Fintype.card S * K) := by
  intro s z
  have hp (t : Fin r → B) :
      (step sample state (v ∘ label) F s (z+displacement v r t))^2 ≤
        e * ∑ a, ∑ b, F a (z+displacement v r t + v b)^2 :=
    pair_square (fun x => label (sample s x)) (fun x => state (sample s x))
      (fun a b => F a (z+displacement v r t + v b)) (hr s)
  refine (Finset.sum_le_sum fun t _ => hp t).trans ?_
  rw [←Finset.mul_sum,Finset.sum_comm,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ he
  refine (Finset.sum_le_sum fun a _ => (expand v r z (F a)).symm.le.trans (hc a z)).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
end Circuit.PhaseSum
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
