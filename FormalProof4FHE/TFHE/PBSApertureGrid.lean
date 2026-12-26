module
public import FormalProof4FHE.TFHE.PBSApertureControl
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Aperture
open Triple.Dormant Response
open Merge (Key Frame state advanceState result good)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool)
local notation "μ" => Merge.keys rows
local notation "ν" => inputLaw rows 1
variable (d : ℕ) (k : Response.Fixed) (z : Frame)

variable {f : ℕ → ℝ}

/-- Bounds on the unresolved part after the first 5,127 continuations. -/
def tests (e : ℕ) (f : ℕ → ℝ) := ∀ j < 28,
  (∑ i ∈ Finset.Ico 5127 (2^(13+j)), f i) ≤
    (2:ℝ)^(13+j) * (1/2^41 - 1/2^(e+1)) - 1/2^35

theorem sum (hf : controls rows t b d f) (n : ℕ) :
    Response.shared rows t b d n ≤ ∑ j ∈ Finset.range n, f j := by
  unfold Response.shared Response.accumulated
  refine (Finset.sum_le_sum fun j _ => (hf (n-1-j)).2 (0+j)).trans_eq ?_
  rw [Finset.sum_range_reflect]

set_option exponentiation.threshold 8192 in
theorem charge : Parity.reserve 5127 ≤ 1/2^35 := Parity.limit (by decide +kernel)

theorem paid (hd : 42 ≤ d) {e : ℕ} (hc : tests e f)
    (j : ℕ) (hj : j < 28) :
    (∑ i ∈ Finset.range (2^(13+j)), min (Countdown.worst rows t d i) (f i)) ≤
    (2:ℝ)^(13+j) * (1/2^41 - 1/2^(e+1)) := by
  have he : 5127 ≤ 2^(13+j) :=
    le_trans (by decide : 5127 ≤ 2^13)
      (pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2) (Nat.le_add_right 13 j))
  rw [←Finset.sum_range_add_sum_Ico _ he]
  have hr := (Countdown.summed rows t d hd 5127 (by decide)).trans charge
  exact (add_le_add ((Finset.sum_le_sum fun _ _ => min_le_left _ _).trans hr)
    ((Finset.sum_le_sum fun _ _ => min_le_right _ _).trans (hc j hj))).trans_eq
      (add_sub_cancel _ _)
end Circuit.Aperture
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
