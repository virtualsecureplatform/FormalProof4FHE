module
public import FormalProof4FHE.TFHE.PBSConeStock
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Cone
open Double Triple.Dormant

set_option exponentiation.threshold 1024
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem used40 (os : List Op) (h : accepts n 847 os) :
    (stockLaw rows (n+1)).real {v | Layer.missed bits t v os} ≤ os.length * (1/2^40) := by
  refine (counted bits rows t _ le_rfl os h).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)

theorem used43 (os : List Op) (h : accepts n 31 os) :
    (stockLaw rows (n+1)).real {v | Layer.missed bits t v os} ≤ os.length * (1/2^43) := by
  refine (counted bits rows t 31 (by decide) os h).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)

theorem outputs40 (os : List Op) (h : accepts n 847 os) :
    (stockLaw rows (n+1)).real (Set.ofPred (Layer.outputFailure bits t os)) ≤
      os.length * (1/2^40) :=
  (measureReal_mono fun v hv => Layer.output_missed bits t os v hv).trans
    (used40 bits rows t os h)

theorem length_le (n : ℕ) (os : List Op) : os.length ≤ total n os := by
  induction os with
  | nil => exact le_rfl
  | cons o os ih =>
    rw [total,List.length_cons]
    refine Nat.add_le_add ih ?_
    rw [cost]
    split_ifs <;> omega

theorem whole (d : ℕ) (hd : d ≤ 847) (os : List Op) (h : accepts n d os)
    (hn : total n os ≤ 959) :
    (stockLaw rows (n+1)).real {v | Layer.missed bits t v os} ≤ 1/2^40 := by
  have hl : (total n os:ℝ) ≤ 959 := by exact_mod_cast hn
  have hg : (os.length:ℝ) ≤ 959 := by exact_mod_cast (length_le n _).trans hn
  exact (joint bits rows t d hd os h).trans (by linarith)

theorem all_outputs (os : List Op) (h : accepts n 847 os) (hn : total n os ≤ 959) :
    (stockLaw rows (n+1)).real (Set.ofPred (Layer.outputFailure bits t os)) ≤ 1/2^40 :=
  (measureReal_mono fun v hv => Layer.output_missed bits t os v hv).trans
    (whole bits rows t _ le_rfl os h hn)

end Circuit.Cone
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
