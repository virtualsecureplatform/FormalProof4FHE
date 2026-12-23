module
public import FormalProof4FHE.TFHE.PBSBackwardDrift
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Backward
open Triple.Dormant
def weight (i : ℕ) : ℝ := 1/(i+1:ℕ)

theorem positive (i : ℕ) : 0 < weight i := by unfold weight;positivity

theorem antitone : Antitone weight := by
  intro i j hij
  exact one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr (by omega))

def harmonic (n : ℕ) := ∑ i ∈ Finset.range n, weight i

theorem doubling (n : ℕ) : harmonic (n+n) ≤ harmonic n + 1 := by
  unfold harmonic
  rw [Finset.sum_range_add]
  refine add_le_add le_rfl ?_
  refine (Finset.sum_le_sum fun i _ => antitone (Nat.le_add_right n i)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range,weight,mul_one_div,div_le_iff₀ (by positivity)]
  simp

theorem logarithmic (i : ℕ) : harmonic (2^i) ≤ i + 1 := by
  induction i with
  | zero => norm_num [harmonic,weight]
  | succ i ih =>
    rw [pow_succ,mul_two,Nat.cast_succ]
    exact (doubling _).trans (add_le_add_left ih _)

def discounted (v : ℕ → ℝ) (n : ℕ) := ∑ i ∈ Finset.range n, v i * weight i

variable (v : ℕ → ℝ) (hv : ∀ i, 0 ≤ v i)

theorem prefix_sum {n g : ℕ} (hg : g ≤ n) (hv : ∀ i, 0 ≤ v i) :
    (∑ i ∈ Finset.range g, v i) ≤ g * discounted v n := by
  cases g with
  | zero => simp
  | succ g =>
    rw [←div_le_iff₀' (by positivity),div_eq_mul_one_div]
    rw [Finset.sum_mul]
    refine (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (antitone (show i ≤ g from Nat.le_of_lt_succ (Finset.mem_range.mp hi))) (hv i)).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hg)
      (fun i _ _ => mul_nonneg (hv i) (positive _).le)
end Circuit.Backward
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
