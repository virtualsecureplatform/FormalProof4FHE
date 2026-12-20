module
public import FormalProof4FHE.TFHE.PBSBundleVolume
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Bundle
open Double Triple.Dormant Fiber
open Pivot (Site col)

open Smooth (Space suffix band)
open CellShift (Noise spread)

set_option exponentiation.threshold 18000

/-- The relative mass of the grouped cover. -/
def discount : ℝ := 673/1000 / 2^22

def price (k : ℕ) := Priority.width k * discount

theorem price_pos (k : ℕ) : 0 < price k := by
  unfold price discount Priority.width
  positivity

theorem discount_le : (273212/284280:ℝ)^394 ≤ discount := by
  norm_num [discount]

theorem volume (cs : List Cipher) (reuse : Bool) (a : Cipher) {k : ℕ}
    (h : Priority.height cs ≤ k) :
    (𝔼 y, flag (cover cs reuse a y)) ≤ price k * CellShift.volume := by
  let s := (Priority.reduce cs).chosen
  let P (c : Choice s) := window (breadth c) (location reuse a (rep cs c))
  have he : (𝔼 y, flag (cover cs reuse a y)) ≤
      ∑ c : Choice s, (𝔼 y, flag (P c y)) := by
    rw [←Finset.expect_sum_comm]
    exact Finset.expect_le_expect fun y _ => union_flags (fun c => P c y)
  refine he.trans ?_
  refine le_trans (Finset.sum_le_sum fun c _ =>
    window_bound (breadth c) (location reuse a (rep cs c))) ?_
  rw [←Finset.sum_div]
  have hc : (Fintype.card (Priority.Record s):ℝ) ≤ Priority.width k :=
    Priority.record_size _ ((Priority.valid cs).1.trans h)
  refine le_trans (div_le_div_of_nonneg_right ((total s).trans
    (mul_le_mul_of_nonneg_right hc (by positivity))) (by positivity)) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    discount_le (Priority.width_pos k)) (by unfold CellShift.volume;positivity))
  rw [CellShift.volume,mul_assoc,←mul_pow,
    show (273212:ℝ)/284280*(284280/4294967296) = 273212/4294967296 by norm_num,div_pow,
    mul_div_assoc]
end Circuit.Bundle
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
