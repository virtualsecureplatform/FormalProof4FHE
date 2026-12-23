module
public import FormalProof4FHE.TFHE.PBSPhaseSumKernel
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

variable [Nonempty X] (D : ℕ)
variable (hr : regular sample label e) (he : 0 ≤ e) (hd : fibres v r D)
variable (hl : r ≤ L.count (v ∘ label))

include hr he hd hl in
theorem dual (s : S) :
    (∑ a, weight sample state L s z a ^ 2) ≤ cost e (Fintype.card S) r D := by
  let f := weight sample state L s z
  have hs := smooth sample state label L (fun _ a => f a) v r z D hr he hd hl
    (K := ∑ a, f a ^ 2) (fun _ => le_rfl) s
  rw [kernel] at hs
  change (∑ a, f a * f a)^2 ≤ _ at hs
  simp only [←sq] at hs
  have hh : 0 ≤ ∑ a, f a ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hh.eq_or_lt with h|h
  · change (∑ a, f a ^ 2) ≤ _
    rw [←h]
    unfold cost
    positivity
  rw [sq] at hs
  exact (mul_le_mul_iff_left₀ h).mp hs

include hr he hd hl in
theorem dual_rev (s : S) (u : A) :
    (∑ a, walk sample state L (finish u) s a ^ 2) ≤ cost e (Fintype.card S) r D := by
  refine Eq.trans_le (Fintype.sum_equiv (Equiv.subLeft u) _ _ ?_)
    (dual sample state label L v r 0 D hr he hd hl s)
  intro a
  simpa only [zero_add,Equiv.subLeft_apply,weight] using
    congrArg (fun t : ℝ => t^2) (translate sample state L a s u 0)
end Circuit.PhaseSum
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
