module
public import FormalProof4FHE.TFHE.PBSShuffleSumMove
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.ShuffleSum
open Double Triple.Dormant Transcript
open scoped Classical
variable {B A : Type} [Fintype B] [AddCommGroup A]
variable {X S Y : Type} [Fintype X] [Fintype S] (sample : S → X → Y) (state : Y → S)
open PhaseSum (walk weight regular)
variable (label : Y → B) {e : ℝ} (hr : regular sample label e) (he : 0 ≤ e)
variable {Q : Type} (v : Q → B → A)

include hr he in
theorem collect (w : B → A) (L : List (Y → A)) (f : A → ℝ)
    (C : ℝ) (hc : 0 ≤ C) (s : S) (z : A)
    (hl : ∀ p, unitMass p → ∀ a, walk sample state L (fun _ => mix w p f) a z ≤ C) :
    walk sample state ((w ∘ label)::L) (fun _ => f) s z ≤
      √(e * Fintype.card S) * C := by
  have hh (a : S) :
      ∑ b, (walk sample state L (fun _ => f) a (z+w b))^2 ≤ C^2 := by
    refine test _ _ fun p hp => ?_
    rw [←move]
    exact hl p hp a
  apply le_of_sq_le_sq _ (by positivity)
  rw [walk,PhaseSum.step,mul_pow,Real.sq_sqrt (by positivity)]
  refine (PhaseSum.pair_square (fun x => label (sample s x)) (fun x => state (sample s x))
    (fun a b => walk sample state L (fun _ => f) a (z+w b)) (hr s)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun a _ => hh a).trans_eq ?_) he
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

def increments (L : List Q) := L.map fun q => v q ∘ label
end Circuit.ShuffleSum
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
