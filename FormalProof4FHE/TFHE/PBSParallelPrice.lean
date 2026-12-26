module
public import FormalProof4FHE.TFHE.PBSParallelCover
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
variable (s : Z) (u : Vector) (v : Bins) (p : ℝ)

theorem sum_bins (F : Bins → ℝ) :
    (∑ z : Bool × Bins, F z.2) = (2 * (Fintype.card Bins:ℝ)) * 𝔼 v, F v := by
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_bool,nsmul_eq_mul,
    Fintype.expect_eq_sum_div_card]
  have hn : (Fintype.card Bins:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  push_cast
  field_simp

variable (X : RingTape → Cipher)

theorem all_choices :
    (𝔼 A, 𝔼 u, 𝔼 v, flag (∃ c, test t k r A (X A) c u v)) ≤
      Fintype.card Choice * (1/2^6928) := by
  rw [Mosaic.swap]
  refine le_trans (Finset.expect_le_expect fun u _ => Finset.expect_le_expect fun v _ =>
    Finset.expect_le_expect fun A _ => union_flags (fun c => test t k r A (X A) c u v)) ?_
  simp only [Finset.expect_sum_comm]
  refine (Finset.sum_le_sum fun c _ => comparison t k r X c).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem price_limit :
    (2 * (Fintype.card Bins:ℝ)) * (Fintype.card Choice * (1/2^6928)) ≤ 2^28 := by
  simp only [Choice,Minor.Small,Bins,Transport.Angles,RoundIdx,Fintype.card_prod,
    Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow]
  norm_num [show stock.n = 630 by rfl]

theorem ordered_bound (hp : 0 ≤ p) :
    (𝔼 A, 𝔼 b, 𝔼 V, flag (ordered t k r A (X A) p b V)) ≤ p * 2^28 := by
  refine le_trans (Finset.expect_le_expect fun A _ => Finset.expect_le_expect fun b _ =>
    cover t k r A (X A) b p) ?_
  refine le_trans (b := 𝔼 A, 𝔼 u, p * ∑ z : Bool × Bins,
    flag (∃ c, test t k r A (X A) c u z.2)) ?_ ?_
  · apply Finset.expect_le_expect
    intro A _
    rw [Finset.expect_comm]
    exact Finset.expect_le_expect fun u _ => shown t k r A (X A) u p hp
  have he (A u) : (∑ z : Bool × Bins, flag (∃ c, test t k r A (X A) c u z.2)) =
      (2*(Fintype.card Bins:ℝ)) * 𝔼 v, flag (∃ c, test t k r A (X A) c u v) :=
    sum_bins (fun v => flag (∃ c, test t k r A (X A) c u v))
  simp only [he,←Finset.mul_expect]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (all_choices t k r X) (by positivity)).trans price_limit) hp
end Circuit.Parallel
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
