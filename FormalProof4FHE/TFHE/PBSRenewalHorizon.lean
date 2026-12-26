module
public import FormalProof4FHE.TFHE.PBSRenewalTerminal
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Renewal
open Triple.Dormant Energy
set_option exponentiation.threshold 8192
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool)
  (g : ℕ) {d : ℕ} {a q : ℝ}

theorem from_terminal (h : covers d a q) (j : ℕ) (hg : g ≤ j+1)
    (hp : Fintype.card Merge.Frame * coincide rows t b j ≤ 2786 + q) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t d (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) := by
  obtain ⟨hd,hu,ha,u,n,hn,ht⟩ := h
  refine (joint rows t b d u n hd hn hu g a ha).trans ?_
  rw [Nat.cast_succ,add_mul,one_mul,add_comm]
  refine add_le_add ?_ (by norm_num [Merge.initialCost])
  rw [div_le_iff₀ (by positivity)]
  have hb := mul_le_mul_of_nonneg_left
    ((add_le_add_left hp (a^2 * bill d u n)).trans ht) (Nat.cast_nonneg (α := ℝ) g)
  linarith only [hb,total rows t b d g j hg]

/-- Last predecessor index that can enter a nontrivial G/2^40 bound. -/
def horizon : ℕ := 2^40-3

theorem universal {v : ℕ} (h : covers d a q)
    (hm : (Fintype.card Merge.Frame:ℝ) ≤ (2786+q)*2^v)
    (hp : coincide rows t b horizon ≤ 1/2^v) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t d (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) := by
  by_cases hg : 2^40 ≤ g+1
  · exact saturation rows t b g hg
  apply from_terminal rows t b g h horizon (by unfold horizon;omega)
  refine (mul_le_mul_of_nonneg_left hp (by positivity : (0:ℝ) ≤ Fintype.card Merge.Frame)).trans ?_
  rwa [←mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
end Circuit.Renewal
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
