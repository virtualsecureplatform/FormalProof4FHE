module
public import FormalProof4FHE.TFHE.PBSNarrowBoot
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Narrow
open Double Triple.Dormant Fiber Smooth
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
variable {α β : Type} [Fintype α] [Fintype β]
variable (G : Cell → RingTape → α → Space) (H : Cell → RingTape → β → Space)
variable (t : ℕ) (R : RingTape)


theorem repeated (x z : Space) (f : Space → Marks)
    (h : ∀ y w, f y = f w → DoubleView.diff x z y = DoubleView.diff x z w) :
    let p := DoubleView.good G t R
    let q := fun i u => f (G i R u)
    DoubleView.overlap p p q q ≤ (2^(t+1))^2 * area x z := by
  refine le_trans ?_ ((DoubleView.lift G G t R (rect x z)).trans
    (mul_le_mul_of_nonneg_left (shift x z).le (by positivity)))
  refine Finset.sum_le_sum fun i _ => Finset.expect_le_expect fun u _ =>
    Finset.sum_le_sum fun j _ => Finset.expect_le_expect fun v _ => monoFlag ?_
  exact fun hh => ⟨hh.1,hh.2.1,DoubleView.equal _ _ _ _ (h _ _ hh.2.2)⟩

theorem relation (x z : Space) (b : Marks) :
    (∑ i, 𝔼 u, ∑ j, 𝔼 v, flag (DoubleView.good G t R i u ∧ DoubleView.good H t R j v ∧
      DoubleView.diff x z (G i R u) + (DoubleView.diff x z (H j R v) + b) = 0)) ≤
      (2^(t+1))^2 * area x z := by
  let f := fun w => -(DoubleView.diff x z w+b)
  have hh (y w) (h : f y = f w) : DoubleView.diff x z y = DoubleView.diff x z w :=
    add_right_cancel (neg_injective h)
  have hl := repeated G t R x z (DoubleView.diff x z) (fun _ _ h => h)
  have hr := repeated H t R x z f hh
  refine le_trans ?_ (DoubleView.compare (DoubleView.good G t R) (DoubleView.good H t R) _ _ hl hr)
  refine Finset.sum_le_sum fun i _ => Finset.expect_le_expect fun u _ =>
    Finset.sum_le_sum fun j _ => Finset.expect_le_expect fun v _ => monoFlag ?_
  exact fun h => ⟨h.1,h.2.1,eq_neg_of_add_eq_zero_left h.2.2⟩
end Circuit.Narrow
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
