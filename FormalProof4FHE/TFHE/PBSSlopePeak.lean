module
public import FormalProof4FHE.TFHE.PBSSlopeSum
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Slope
open Double Triple.Dormant Fiber Smooth Rectangle
theorem peak (n : ℕ) (f : Fin (n+1) → ℤ) (h : ∀ r, -3 ≤ f r ∧ f r ≤ 3) :
    (∏ r, choices (decide (r.val = n)) (f r)) ≤
      height n (∑ r, f r * (4:ℤ)^r.val) := by
  induction n with
  | zero => simp [height]
  | succ n ih =>
    let g (i : Fin (n+1)) := f i.succ
    rw [Fin.sum_univ_succ,Fin.prod_univ_succ]
    have hs : (∑ i : Fin (n+1), f i.succ * (4:ℤ)^i.succ.val) =
        4 * (∑ i, g i * 4^i.val) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.val_succ,pow_succ]
      unfold g
      ring
    rw [hs,Fin.val_zero,pow_zero,mul_one]
    simp only [Nat.zero_ne_add_one,decide_false,Fin.val_succ,Nat.succ_inj]
    refine le_trans ?_ (step n _ _ (h 0))
    exact Nat.mul_le_mul_left _ (ih g fun i => h i.succ)

def position (a b : ℤ) :=
  ∑ r : Fin 7, (signedDigit 2 7 a r - signedDigit 2 7 b r) * (4:ℤ)^r.val

def Pieces (a b : ℤ) :=
  ∀ r : Fin 7, Allowed (decide (r.val = 6)) (idx a r,idx b r)

instance (a b : ℤ) : Fintype (Pieces a b) := by unfold Pieces;infer_instance

theorem pieces (a b : ℤ) : Fintype.card (Pieces a b) ≤ height 6 (position a b) := by
  unfold Pieces
  rw [Fintype.card_pi]
  let f := fun r : Fin 7 => signedDigit 2 7 a r - signedDigit 2 7 b r
  refine le_trans ?_ (peak 6 f ?_)
  · apply Finset.prod_le_prod
    intro r _
    simpa only [val_idx,f] using local_bound (decide (r.val = 6)) (idx a r,idx b r)
  intro r
  have ha := digit_interval a r
  have hb := digit_interval b r
  unfold f
  omega
end Circuit.Slope
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
