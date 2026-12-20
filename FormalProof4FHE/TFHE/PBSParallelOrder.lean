module
public import FormalProof4FHE.TFHE.PBSParallelPrice
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Parallel
open Double Triple.Dormant Fiber Minor TwoStep
set_option exponentiation.threshold 20000
open Merge (Key Frame follow advanceState representative)
open Stride (floor4 coarse)
variable (t : Twiddles) (k : Secret) (r : RowWords)
variable (R : RingTape) (x y : Cipher) (W : SwitchMasks)
local notation "S" => secret k
open Basin (Bins price)
variable (a b : Frame)

def cost (a : Frame) := price a.2

theorem nonneg : 0 ≤ cost a := by
  unfold cost price
  exact Finset.prod_nonneg fun i _ => Basin.positive (a.2 i)

theorem average : (𝔼 a, cost a) ≤ 3/2^6931 := by
  rw [← Finset.univ_product_univ,Finset.expect_product]
  exact Finset.expect_le Finset.univ_nonempty fun _ _ => Basin.average

def occurs (a b : Frame) (A : RingTape) (V : SwitchMasks) :=
  ordered t k r A (follow t a k A r) (cost a) b V

theorem order_mean :
    (𝔼 a, 𝔼 b, 𝔼 A, 𝔼 V, flag (occurs t k r a b A V)) ≤ 3/2^6903 := by
  refine le_trans (b := 𝔼 a, cost a * 2^28) ?_ ?_
  · apply Finset.expect_le_expect
    intro z _
    rw [Finset.expect_comm]
    exact ordered_bound t k r (cost z) (fun A => follow t z k A r) (nonneg z)
  rw [←Finset.expect_mul]
  exact (mul_le_mul_of_nonneg_right average (by positivity)).trans (by norm_num)

theorem symm_multiple (h : multiple x y) : multiple y x := by
  rcases h with h|h
  · exact Or.inl h.symm
  exact Or.inr (by rw [h,neg_neg])

theorem symm_diff {z w : Cipher} (h : Minor.difference y x w z) :
    Minor.difference x y z w := by
  obtain ⟨d,hy,hx,he⟩ := h
  exact ⟨-d,by rw [neg_eval,hx,neg_zero],by rw [neg_eval,hy,neg_zero],
    by rw [neg_eval,neg_eval,neg_sub_neg,he]⟩

theorem reverse (h : rigid t k r R x y W) : rigid t k r R y x W :=
  ⟨fun hd => h.1 (symm_diff x y hd),Eq.symm h.2⟩

def retained (a : Frame) :=
  active (follow t a k R r) ∧ clean t k r R a

theorem either (ha : retained t k r R a) (hb : retained t k r R b)
    (h : multiple (follow t a k R r) (follow t b k R r))
    (hr : rigid t k r R (follow t a k R r) (follow t b k R r) W) :
    occurs t k r a b R W ∨ occurs t k r b a R W := by
  rcases le_total (cost b) (cost a) with hp|hp
  · exact Or.inl ⟨ha.1,h,hb.2,hp,hr⟩
  exact Or.inr ⟨hb.1,symm_multiple _ _ h,ha.2,hp,reverse _ _ _ _ _ _ _ hr⟩
end Circuit.Parallel
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
