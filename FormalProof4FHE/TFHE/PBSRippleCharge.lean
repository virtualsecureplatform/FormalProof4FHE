module
public import FormalProof4FHE.TFHE.PBSRippleSigned
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Ripple
open Double Triple.Dormant Fiber Priority Cascade
open Merge (Frame Key advanceState)
open Backward (danger)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool) {d : ℕ}
local notation "μ" => Merge.keys rows
set_option exponentiation.threshold 8192
open Response (unpaid accumulated future localCost)
open Aperture (controls)

theorem budget (i n : ℕ) :
    unpaid rows t b d i n ≤ 311 * Backward.mass μ (danger t d n) := by
  rw [Backward.from_keys,←Response.average rows (fun z a => danger t d n a z),
    ←Response.mean_mul]
  refine Response.mean_le rows fun k => ?_
  have hn (z : Frame) : 0 ≤ future t d k n z :=
    Finset.expect_nonneg fun _ _ => flag_nonneg _
  refine (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right
    (Aperture.density rows t b d k i z) (hn z)).trans_eq ?_
  change (∑ z, Aperture.maximum * future t d k n z) =
    311 * 𝔼 z, future t d k n z
  rw [←Finset.mul_sum,Aperture.maximum,Fintype.expect_eq_sum_div_card]
  ring

theorem corrections (i n : ℕ) :
    accumulated (Response.correction rows t b d) i n ≤
    311 * Backward.mass μ (danger t d n) := by
  refine le_trans ?_ (budget rows t b i n)
  rw [Response.expand]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => Response.local_nonneg _ _ _ _ _ _)

theorem block (hd : 42 ≤ d) (hu : d ≤ 55) (i : ℕ) {n : ℕ} (hn : n ≤ 5272) :
    accumulated (Response.correction rows t b d) i n ≤ 311 / 2^49 := by
  refine (corrections rows t b i n).trans ((mul_le_mul_of_nonneg_left
    (through5272 rows t hd hu hn) (by norm_num : (0:ℝ) ≤ 311)).trans_eq ?_)
  norm_num
end Circuit.Ripple
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
