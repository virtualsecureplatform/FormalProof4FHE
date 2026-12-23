module
public import FormalProof4FHE.TFHE.PBSCountdownDiscount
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

open Merge (advanceState)
set_option exponentiation.threshold 8192

def remainder :=
  remaining μ (advanceState t) (Backward.bad t d) (Backward.allowed t d) 5000 (2^40)

theorem strip (hd : 42 ≤ d) {e : ℕ} (h : Mixed.witness d e) (he : 125 ≤ e) :
    remainder rows t d ≤ Backward.risk rows t d ∧
    Backward.risk rows t d ≤ 41*(1/2^61) + remainder rows t d := by
  have hr := bracket μ (advanceState t) (Backward.bad t d) (Backward.allowed t d) 5000 (2^40)
  refine ⟨hr.1,hr.2.trans (add_le_add ?_ le_rfl)⟩
  exact mul_le_mul ((Backward.logarithmic 40).trans (by norm_num))
    (uniform_first rows t d hd h he 5001 le_rfl) (Backward.mass_nonneg _ _) (by norm_num)

theorem guarantee (hd : 42 ≤ d) (hu : d ≤ 55) {e : ℕ}
    (h : Mixed.witness d e) (he : 125 ≤ e)
    (hc : remainder rows t d ≤ 711/2^61) (g : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t d (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) := by
  by_cases hs : 2^40 ≤ g+1
  · exact Renewal.saturation rows t b g hs
  have hp : Backward.risk rows t d ≤ 752/2^61 :=
    (strip rows t d hd h he).2.trans ((add_le_add le_rfl hc).trans_eq (by norm_num))
  refine (Backward.initial rows t b hd hu g).trans
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
      ((Backward.controls μ (advanceState t) (Backward.bad t d) (Backward.allowed t d) g (2^40) (by omega)).trans
        (mul_le_mul_of_nonneg_left hp (by positivity))) (by norm_num))).trans ?_)
  rw [Nat.cast_succ,add_mul,one_mul,add_comm (_ * (1/2^40):ℝ),mul_left_comm]
  exact add_le_add (by norm_num [Overflow.entry]) (mul_le_mul_of_nonneg_left (by norm_num) (by positivity))

theorem all42 (hc : remainder rows t 42 ≤ 711/2^61) (g : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 42 (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) :=
  guarantee rows t b 42 (by decide) (by decide) Compensated.reference42 (by decide) hc g

theorem all44 (hc : remainder rows t 44 ≤ 711/2^61) (g : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 44 (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) :=
  guarantee rows t b 44 (by decide) (by decide) Compensated.reference44 (by decide) hc g

theorem all46 (hc : remainder rows t 46 ≤ 711/2^61) (g : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 46 (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) :=
  guarantee rows t b 46 (by decide) (by decide) Compensated.reference46 (by decide) hc g

theorem all48 (hc : remainder rows t 48 ≤ 711/2^61) (g : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 48 (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) :=
  guarantee rows t b 48 (by decide) (by decide) Compensated.reference48 (by decide) hc g

theorem all55 (hc : remainder rows t 55 ≤ 711/2^61) (g : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 55 (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) :=
  guarantee rows t b 55 (by decide) (by decide) Compensated.reference55 (by decide) hc g
end Circuit.Countdown
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
