module
public import FormalProof4FHE.TFHE.PBSProfilePool
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Profile
open Triple.Dormant Coupled
variable {n : ℕ} (bits : Fin (n+1) → Bool) (t : Twiddles) (rows : RowLaws stock)
    (os : List Op)

theorem loss42 (h : loss bits t rows os (2^76) (2^81) ≤ room os.length) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 42 os)) ≤
      os.length * (1/2^40) :=
  sufficient bits t rows os (by decide) (by decide) (by positivity) (by positivity)
    ((mul_le_mul_of_nonneg_left Address.bill42 (by positivity : (0:ℝ) ≤ 2^76)).trans (by norm_num))
    ((mul_le_mul_of_nonneg_left Dense.bill42 (by positivity : (0:ℝ) ≤ 2^81)).trans (by norm_num)) h

theorem loss44 (h : loss bits t rows os (2^84) (2^71) ≤ room os.length) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 44 os)) ≤
      os.length * (1/2^40) :=
  sufficient bits t rows os (by decide) (by decide) (by positivity) (by positivity)
    ((mul_le_mul_of_nonneg_left Address.bill44 (by positivity : (0:ℝ) ≤ 2^84)).trans (by norm_num))
    ((mul_le_mul_of_nonneg_left Dense.bill44 (by positivity : (0:ℝ) ≤ 2^71)).trans (by norm_num)) h

theorem loss48 (h : loss bits t rows os (2^98) (2^53) ≤ room os.length) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 48 os)) ≤
      os.length * (1/2^40) :=
  sufficient bits t rows os (by decide) (by decide) (by positivity) (by positivity)
    ((mul_le_mul_of_nonneg_left Address.bill48 (by positivity : (0:ℝ) ≤ 2^98)).trans (by norm_num))
    ((mul_le_mul_of_nonneg_left Dense.bill48 (by positivity : (0:ℝ) ≤ 2^53)).trans (by norm_num)) h

theorem cached {d : ℕ} (hd : 42 ≤ d)
    (h : (stockLaw rows (n+1)).real
      (Set.ofPred (Tilt.failure bits t d (Cone.distinct n os))) ≤
        (Cone.distinct n os).length * (1/2^40)) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤
      (Cone.distinct n os).length * (1/2^40) :=
  (measureReal_mono fun v => compact bits t hd os v).trans h

theorem self42 (b : Fin 1 → Bool) (m : ℕ)
    (h : condition b t rows (chain m) 34 39) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 42 (chain m))) ≤ m * (1/2^40) := by
  simpa only [chain,List.length_replicate] using joint42 b t rows (chain m) h
end Circuit.Profile
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
