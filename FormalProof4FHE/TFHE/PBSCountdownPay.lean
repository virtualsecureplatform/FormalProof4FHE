module
public import FormalProof4FHE.TFHE.PBSCountdownCount
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Countdown
open Triple.Dormant
open Merge (Key Frame)
open Response (attach)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool) (d : ℕ)
variable (k : Response.Fixed) (z : Frame)
local notation "μ" => Merge.keys rows

set_option exponentiation.threshold 8192

theorem shorter {e : ℕ} (he : 125 ≤ e) :
    Response.limit e ≤ 1/2^112 := by
  have hh : (1:ℝ)/2^e ≤ 1/2^125 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) he)
  refine le_trans (b := Response.limit 125) ?_ (by norm_num [Response.limit])
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hh (by norm_num)) le_rfl) (by norm_num)

set_option maxRecDepth 20000 in
theorem allowance :
    5001*((1:ℝ)/2^112) + Parity.reserve 5001 ≤ 1/2^61 := by
  have h := (Rat.cast_le (K := ℝ)).mpr
    (show 5001*(1/2^112) + Parity.bill 5001 ≤ 1/2^61 by decide +kernel)
  rw [Rat.cast_add,Parity.bill_eq] at h
  push_cast at h
  exact h

theorem uniform_first (hd : 42 ≤ d) {e : ℕ} (h : Mixed.witness d e) (he : 125 ≤ e)
    (g : ℕ) (hg : g ≤ 5001) :
    Backward.mass μ (Backward.danger t d g) ≤ 1/2^61 := by
  refine (danger rows t d hd h g (by omega)).trans ((add_le_add ?_
    (Parity.reserve_mono hg)).trans allowance)
  refine (mul_le_mul_of_nonneg_left (shorter he) (Nat.cast_nonneg _)).trans ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hg) (by positivity)

theorem uniform42 :
    Backward.mass μ (Backward.danger t 42 4096) ≤ 1/2^188 := by
  refine (danger rows t 42 (by decide) Compensated.reference42 4096 (by decide)).trans ?_
  exact (add_le_add le_rfl Parity.first4096).trans (by norm_num [Response.limit])

theorem uniform44 :
    Backward.mass μ (Backward.danger t 44 4096) ≤ 1/2^182 := by
  refine (danger rows t 44 (by decide) Compensated.reference44 4096 (by decide)).trans ?_
  exact (add_le_add le_rfl Parity.first4096).trans (by norm_num [Response.limit])

theorem uniform46 :
    Backward.mass μ (Backward.danger t 46 4096) ≤ 1/2^163 := by
  refine (danger rows t 46 (by decide) Compensated.reference46 4096 (by decide)).trans ?_
  exact (add_le_add le_rfl Parity.first4096).trans (by norm_num [Response.limit])

theorem uniform48 :
    Backward.mass μ (Backward.danger t 48 4096) ≤ 1/2^146 := by
  refine (danger rows t 48 (by decide) Compensated.reference48 4096 (by decide)).trans ?_
  exact (add_le_add le_rfl Parity.first4096).trans (by norm_num [Response.limit])

theorem uniform55 :
    Backward.mass μ (Backward.danger t 55 4096) ≤ 1/2^100 := by
  refine (danger rows t 55 (by decide) Compensated.reference55 4096 (by decide)).trans ?_
  exact (add_le_add le_rfl Parity.first4096).trans (by norm_num [Response.limit])
end Circuit.Countdown
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
