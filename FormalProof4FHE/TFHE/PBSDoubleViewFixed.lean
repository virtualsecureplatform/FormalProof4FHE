module
public import FormalProof4FHE.TFHE.PBSDoubleViewLift
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.DoubleView
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Slope (heavy)
variable {α β : Type} [Fintype α] [Fintype β]
variable (G : Cell → RingTape → α → Space) (H : Cell → RingTape → β → Space)
variable (t : ℕ) (R : RingTape)

def diff (x z y : Space) := label x y - label z y

theorem equal (x z y w : Space) (h : diff x z y = diff x z w) :
    rect x z y w := by
  unfold diff at h
  rw [rect,h]
  abel

theorem repeated (x z : Space) (f : Space → Marks)
    (h : ∀ y w, f y = f w → diff x z y = diff x z w) :
    let p := good G t R
    let q := fun i u => f (G i R u)
    overlap p p q q ≤ (2^(t+1))^2 * allowance x z := by
  refine le_trans ?_ ((lift G G t R (rect x z)).trans
    (mul_le_mul_of_nonneg_left (enlarged x z) (by positivity)))
  refine Finset.sum_le_sum fun i _ => Finset.expect_le_expect fun u _ =>
    Finset.sum_le_sum fun j _ => Finset.expect_le_expect fun v _ => monoFlag ?_
  exact fun hh => ⟨hh.1,hh.2.1,equal _ _ _ _ (h _ _ hh.2.2)⟩

theorem fixed (x z : Space) (b : Marks) :
    (∑ i, 𝔼 u, ∑ j, 𝔼 v, flag (good G t R i u ∧ good H t R j v ∧
      diff x z (G i R u) + (diff x z (H j R v) + b) = 0)) ≤
      (2^(t+1))^2 * allowance x z := by
  let f := fun w => -(diff x z w+b)
  have hh (y w) (h : f y = f w) : diff x z y = diff x z w :=
    add_right_cancel (neg_injective h)
  have hl := repeated G t R x z (diff x z) (fun _ _ h => h)
  have hr := repeated H t R x z f hh
  refine le_trans ?_ (compare (good G t R) (good H t R) _ _ hl hr)
  refine Finset.sum_le_sum fun i _ => Finset.expect_le_expect fun u _ =>
    Finset.sum_le_sum fun j _ => Finset.expect_le_expect fun v _ => monoFlag ?_
  exact fun h => ⟨h.1,h.2.1,eq_neg_of_add_eq_zero_left h.2.2⟩
end Circuit.DoubleView
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
