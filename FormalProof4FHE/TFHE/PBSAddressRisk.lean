module
public import FormalProof4FHE.TFHE.PBSAddressSupport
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
local notation "μ" => stockLaw rows (n+1)
local notation "ν" => Measure.prod (stockLaw rows (n+1)) (testLaw rows)

def excess (K : ℝ) :=
  difference μ ν P (actual bits t os o) (score bits t os o) K

def pairs :=
  ∑ y, Transport.mass μ P (actual bits t os o) y ^ 2 / (ν).real {z | score bits t os o z = y}

theorem excess_nonneg (K : ℝ) : 0 ≤ excess bits t os o rows P K :=
  nonneg _ _ _ _ _ _

theorem excess_bound {K : ℝ} (hk : 0 < K) :
    excess bits t os o rows P K ≤ pairs bits t os o rows P / (4*K) := by
  rw [excess,difference,pairs,Finset.sum_div]
  refine Finset.sum_le_sum fun y _ => ?_
  refine Transport.quadratic K hk _ _ measureReal_nonneg ?_
  exact supported _ _ P (sample bits t os o) (observe bits t os o)
    (sample_atom bits t os o rows) y

theorem local_bound (d : ℕ) {K : ℝ} (hk : 0 ≤ K) :
    (μ).real {w | P w ∧ outside bits t os o d w} ≤
      K * bill d + excess bits t os o rows P K := by
  refine (measureReal_mono ?_).trans ((compare μ ν P (actual bits t os o)
    (score bits t os o) K hk (alert d)).trans
    (add_le_add (mul_le_mul_of_nonneg_left (reference bits t os o rows d) hk) le_rfl))
  exact fun w h => ⟨h.1,detect bits t os o d w h.2⟩
end Circuit.Address
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
