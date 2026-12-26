module
public import FormalProof4FHE.TFHE.PBSAddressRisk
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Address
open Triple.Dormant
variable {n : ℕ} (bits : Fin (n+1) → Bool) (t : Twiddles) (os : List Op) (o : Op)
    (rows : RowLaws stock) (P : Batch (n+1) → Prop)

theorem tolerance {d b a : ℕ} (hb : bill d ≤ 1/2^b)
    (h : pairs bits t os o rows P * 2^(2*a) ≤ 2^b) :
    (stockLaw rows (n+1)).real {w | P w ∧ outside bits t os o d w} ≤ 1/2^a := by
  let K : ℝ := 2^b/(2*2^a)
  have hk : 0 < K := by unfold K;positivity
  refine (local_bound bits t os o rows P d hk.le).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left hb hk.le)
    (excess_bound bits t os o rows P hk)).trans ?_
  unfold K
  rw [mul_comm 2 a,pow_mul] at h
  field_simp
  linarith only [h]

theorem local42 :
    (stockLaw rows (n+1)).real {w | P w ∧ outside bits t os o 42 w} ≤
      1/2^42 + excess bits t os o rows P (2^76) :=
  (local_bound bits t os o rows P 42 (by norm_num : (0:ℝ) ≤ 2^76)).trans
    (add_le_add_left ((mul_le_mul_of_nonneg_left bill42 (by norm_num :
      (0:ℝ) ≤ 2^76)).trans (by norm_num)) _)

theorem pairs42 (h : pairs bits t os o rows P ≤ 2^34) :
    (stockLaw rows (n+1)).real {w | P w ∧ outside bits t os o 42 w} ≤ 1/2^42 :=
  tolerance bits t os o rows P bill42
    ((mul_le_mul_of_nonneg_right h (by positivity)).trans (by norm_num))

theorem local48 :
    (stockLaw rows (n+1)).real {w | P w ∧ outside bits t os o 48 w} ≤
      1/2^42 + excess bits t os o rows P (2^98) :=
  (local_bound bits t os o rows P 48 (by norm_num : (0:ℝ) ≤ 2^98)).trans
    (add_le_add_left ((mul_le_mul_of_nonneg_left bill48 (by norm_num :
      (0:ℝ) ≤ 2^98)).trans (by norm_num)) _)

theorem pairs48 (h : pairs bits t os o rows P ≤ 2^56) :
    (stockLaw rows (n+1)).real {w | P w ∧ outside bits t os o 48 w} ≤ 1/2^42 :=
  tolerance bits t os o rows P bill48
    ((mul_le_mul_of_nonneg_right h (by positivity)).trans (by norm_num))
end Circuit.Address
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
