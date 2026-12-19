module
public import FormalProof4FHE.TFHE.PBSSchurAverage
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Schur
open Double Triple.Dormant Fiber Smooth Rectangle
theorem pay_single {α : Type} [Fintype α] (f : α → ℝ) (hf : ∀ t, 0 ≤ f t)
    (P : α → Prop) (p : α) (hp : P p) :
    f p ≤ ∑ t, f t * flag (P t) := by
  refine le_trans ?_ (Finset.single_le_sum (f := fun t => f t * flag (P t))
    (fun t _ => mul_nonneg (hf t) (flag_nonneg _)) (Finset.mem_univ p))
  rw [flag_true hp,mul_one]

theorem witness (x x' y y' : Space) (h : rect x x' y y') (m n : Offset) :
    potential x' y' ≤ row x y (x'+widen m,y'+widen n) := by
  have hh (i) : alternating (pair x y i) (pair x' y i) (pair x y' i) (pair x' y' i) = 0 := by
    unfold alternating Rectangle.pair
    ring
  choose p hp hb hc using fun i => coord _ _ _ _ (hh i) (congrFun h i) (m i) (n i)
  have ht : pins x y p (x'+widen m,y'+widen n) := by
    constructor
    · intro i
      refine ((plus_word x' m i).sub_left (-((y i).val:ℤ))).trans ?_
      rw [show -((y i).val:ℤ) - ((x' i).val + ((m i).val:ℤ)) =
        pair x' y i - (m i).val by unfold Rectangle.pair;ring]
      exact hb i
    intro i
    refine ((plus_word y' n i).sub_left (-((x i).val:ℤ))).trans ?_
    rw [show -((x i).val:ℤ) - ((y' i).val + ((n i).val:ℤ)) =
      pair x y' i - (n i).val by unfold Rectangle.pair;ring]
    exact hc i
  refine le_trans ?_ (pay_single (price x y) (price_nonneg x y)
    (fun t => pins x y t (x'+widen m,y'+widen n)) p ht)
  unfold price potential
  exact le_of_eq (Finset.prod_congr rfl fun i _ => (hp i).symm)

theorem opposite (x x' y y' : Space) (h : rect x x' y y') : rect x' x y' y := by
  unfold rect at *
  exact Eq.trans (by abel) h

end Circuit.Schur
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
