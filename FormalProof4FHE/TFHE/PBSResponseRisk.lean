module
public import FormalProof4FHE.TFHE.PBSResponseActual
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Response
open Triple.Dormant
open Merge (Key Frame state advanceState result good)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool)
local notation "μ" => Merge.keys rows
local notation "ν" => inputLaw rows 1
variable (d : ℕ) (k : Fixed) (z : Frame)

theorem majorant (i j : ℕ) :
    (∑ z, mass rows t b d k i z * charge t d k z j) ≤
      2786 * (𝔼 z, charge t d k z j) := by
  refine (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right
    (density rows t b d k i z) (Finset.expect_nonneg fun _ _ => flag_nonneg _)).trans_eq ?_
  rw [←Finset.mul_sum,cap,Fintype.expect_eq_sum_div_card]
  unfold charge
  ring

theorem envelope (j : ℕ) :
    mean rows (fun k => 𝔼 z, charge t d k z j) ≤
      Backward.mass μ (Backward.bad t d) + (𝔼 z, (μ).real (Set.ofPred (Merge.silent t z))) := by
  rw [Backward.from_keys,←Finset.expect_add_distrib]
  unfold charge stop
  rw [average rows (fun z a => Backward.bad t d a z ∨ Merge.silent t z a ∧
    Backward.move (advanceState t) (Backward.bad t d) (Backward.allowed t d)
      (Backward.danger t d j) a z)]
  refine Finset.expect_le_expect fun z _ => ?_
  exact (measureReal_mono (fun a h => Or.imp id And.left h)
    (measure_ne_top _ _)).trans (measureReal_union_le _ _)

def limit (e : ℕ) : ℝ := 2786 * (2 * (1/2^e) + 1/2^2075)

theorem local_le (hd : 42 ≤ d) {e : ℕ} (h : Mixed.witness d e) (i j : ℕ) :
    localCost rows t b d i j ≤ limit e := by
  refine (mean_le rows fun k => majorant rows t b d k i j).trans ?_
  rw [mean_mul]
  exact mul_le_mul_of_nonneg_left ((envelope rows t d j).trans
    (add_le_add (Backward.one rows t hd h) (Merge.quiet_keys rows t))) (by norm_num)
end Circuit.Response
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
