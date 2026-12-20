module
public import FormalProof4FHE.TFHE.PBSTentReflect
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Tent
open Double Triple.Dormant Fiber Smooth Rectangle
open Slope (Delta height)

def word (x y : Word) : ℝ :=
  cost ((y.val:ℤ) - x.val) / (2*(4294967296:ℝ))

def rate : ℝ := 6378880 * 120478210162 / (2*4294967296^2)

theorem sum_cost {α β : Type} [Fintype α] [Fintype β]
    (H : β → ℕ) (V : β → α → ℕ) (b c : ℕ)
    (hh : ∑ d, H d = b) (hv : ∀ d, ∑ i, V d i = c) :
    (∑ i, ∑ d, H d * V d i) = b*c := by
  rw [Finset.sum_comm]
  simp only [←Finset.mul_sum,hv,←Finset.sum_mul,hh]

theorem total_cost (F : Word → ℤ)
    (h : ∀ d : Delta, (∑ i : Word, fee (res d (F i))) = 120478210162) :
    (∑ i, cost (F i)) = 6378880 * 120478210162 :=
  sum_cost (fun d : Delta => height 6 d.val) (fun d i => fee (res d (F i)))
    _ _ exact_count.1 h

theorem average_of {α : Type} [Fintype α] (V : α → ℕ)
    (hc : Fintype.card α = 4294967296)
    (hs : ∑ i, V i = 6378880 * 120478210162) :
    (𝔼 i, (V i:ℝ) / (2*4294967296)) = rate := by
  rw [Fintype.expect_eq_sum_div_card,←Finset.sum_div,←Nat.cast_sum,hs,hc]
  norm_num [rate]

theorem mean_bound (F : Word → ℤ)
    (h : ∀ d : Delta, (∑ i : Word, fee (res d (F i))) = 120478210162) :
    (𝔼 i, (cost (F i):ℝ) / (2*4294967296)) = rate :=
  average_of (fun i => cost (F i)) (Fintype.card_fin _) (total_cost F h)

theorem row (x : Word) : (𝔼 y, word x y) = rate := by
  unfold word
  apply mean_bound (fun y => (y.val:ℤ) - x.val)
  intro d
  unfold res
  refine Eq.trans ?_ (translate (-(x.val:ℤ)-d.val*262144))
  refine Finset.sum_congr rfl fun i _ => congrArg fee (congrArg centered ?_)
  ring

theorem column (y : Word) : (𝔼 x, word x y) = rate := by
  unfold word
  apply mean_bound (fun x => (y.val:ℤ) - x.val)
  intro d
  unfold res
  refine Eq.trans ?_ (reflect ((y.val:ℤ)-d.val*262144))
  refine Finset.sum_congr rfl fun i _ => congrArg fee (congrArg centered ?_)
  ring
end Circuit.Tent
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
