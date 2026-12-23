module
public import FormalProof4FHE.TFHE.PBSTransportCount
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Transport
open Triple.Dormant
variable {Ω Y U : Type} [MeasurableSpace Ω]
    [Fintype Y] [Fintype U] [Nonempty U] (μ : Measure Ω) [IsFiniteMeasure μ]
    (P : Ω → Prop) (v : Ω → U) (g : Ω → U → Y)
local notation "obs" => (fun x => g x (v x))

/-- Additive discrepancy after paying a multiplicative factor. Both
masses include the base samples present in the observation. -/
def extra (k : ℝ) :=
  ∑ y, max (mass μ P obs y - k * target μ g y) 0

omit [IsFiniteMeasure μ] [Nonempty U] in
theorem extra_nonneg (k : ℝ) : 0 ≤ extra μ P v g k :=
  Finset.sum_nonneg fun _ _ => le_max_right _ _

def collision :=
  ∑ y, mass μ P obs y ^ 2 / target μ g y

theorem quadratic (k : ℝ) (hk : 0 < k) (m q : ℝ) (hq : 0 ≤ q) (hs : q = 0 → m = 0) :
    max (m - k*q) 0 ≤ (m^2/q)/(4*k) := by
  rcases hq.eq_or_lt with h|h
  · rw [hs h.symm,←h]
    simp
  apply max_le _ (by positivity)
  rw [le_div_iff₀ (by positivity),le_div_iff₀ h]
  nlinarith only [sq_nonneg (m-2*k*q)]

theorem extra_bound (k : ℝ) (hk : 0 < k) :
    extra μ P v g k ≤ collision μ P v g / (4*k) := by
  rw [collision,Finset.sum_div]
  refine Finset.sum_le_sum fun y _ => quadratic k hk _ _ ?_ (support μ P v g y)
  exact Finset.expect_nonneg fun _ _ => measureReal_nonneg

end Circuit.Transport
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
