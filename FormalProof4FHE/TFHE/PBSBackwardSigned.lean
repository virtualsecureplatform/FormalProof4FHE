module
public import FormalProof4FHE.TFHE.PBSBackwardSharp
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Backward
open Triple.Dormant
variable {K Z : Type} [Fintype K] [MeasurableSpace K] [Fintype Z]
  (μ : Measure K) (T : K → Z → Z) (B A : K → Z → Prop)

def loadAt (n : ℕ) (k : K) (z : Z) :=
  discounted (fun i => flag (reach T B A i k z)) n

/-- Signed correlation of the incoming count with future first hits.
It ignores any part of the graph from which a hit is impossible. -/
def correction (n : ℕ) :=
  average μ (fun k z => (degree T B A k z - 1) * loadAt T B A n k z)

omit [Fintype Z] [Fintype K] [MeasurableSpace K] in
theorem avoids (n : ℕ) (k : K) (z : Z) (h : ¬reach T B A n k z) :
    loadAt T B A n k z = 0 := by
  unfold loadAt discounted
  refine Finset.sum_eq_zero fun i hi => ?_
  have he : ¬reach T B A i k z := by
    intro hv
    obtain ⟨j,hj,hw⟩ := (hit T B A k z i).mp hv
    exact h ((hit T B A k z n).mpr ⟨j,hj.trans (Finset.mem_range.mp hi),hw⟩)
  simp only [flag_false he,zero_mul]

theorem signed (n : ℕ) :
    correction μ T B A n = discounted (fun i => drift μ T B A (reach T B A i)) n := by
  simp only [correction,average,loadAt,discounted,drift,Finset.mul_sum,← mul_assoc,
    Finset.expect_sum_comm,← Finset.expect_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]

def cost (n : ℕ) := discounted (fun i => mass μ (layer T B A i)) n

theorem identity (n : ℕ) :
    cost μ T B A n = harmonic n * mass μ B + correction μ T B A n := by
  rw [signed,←optimal]
  simp only [cost,discounted,first_hit,add_mul,Finset.sum_add_distrib]

theorem controls (g n : ℕ) (hg : g ≤ n) :
    mass μ (reach T B A g) ≤ g * cost μ T B A n := by
  rw [by_layer]
  exact prefix_sum _ hg fun _ => mass_nonneg _ _

theorem converse (n : ℕ) (b : ℝ) (h : ∀ g ≤ n, mass μ (reach T B A g) ≤ g*b) :
    cost μ T B A n ≤ harmonic n * b :=
  sharp _ b n (fun g hg => (by_layer μ T B A g).symm.le.trans (h g hg))
end Circuit.Backward
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
