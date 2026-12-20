module
public import FormalProof4FHE.TFHE.PBSEighthTotal
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Eighth
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
open Quarter (low gain scale)
variable {n : ℕ}
set_option exponentiation.threshold 18000

variable (rows : RowLaws stock) (bits : Fin (n+1) → Bool) (t : Twiddles) (os : List Op)
local notation "G" => List.length os
local notation "op" => ((0,0) : Op)
local notation "P" => Measure.real (stockLaw rows (n+1)) (Set.ofPred (Tilt.failure bits t 72 os))

theorem program (hl : Fiber.linked os) (hh : ∀ o ∈ os, o = op) (hn : G ≤ 5517) :
    P ≤ risk rows bits t os + G * (1/2^41) := by
  rcases Nat.eq_zero_or_pos G with hg|hg
  · have hz : 0 ≤ risk rows bits t os := by
      unfold risk Hybrid.mean
      exact Finset.sum_nonneg fun _ _ => mul_nonneg measureReal_nonneg
        (Finset.expect_nonneg fun _ _ => flag_nonneg _)
    have he : Set.ofPred (Tilt.failure bits t 72 os) = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ h => by
        obtain ⟨j,hj,_⟩ := h
        omega
    rw [he,measureReal_empty,hg,Nat.cast_zero,zero_mul,add_zero]
    exact hz
  have he : (1:ℝ) ≤ G := by exact_mod_cast hg
  linarith only [Quarter.paidRisk rows bits t os hl hn,Quarter.price_le rows bits t os hn,
    cover rows bits t os hh hn,he]

theorem probability (g : ℕ) (hn : g ≤ 5517) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 72 (chain g))) ≤
      risk rows bits t (chain g) + g * (1/2^41) := by
  have he : ∀ o ∈ chain g, o = op := by
    intro o ho
    exact (List.mem_replicate.mp ho).2
  simpa only [chain,List.length_replicate] using
    program rows bits t (chain g) (Fiber.self_linked g) he (by simpa [chain])
end Circuit.Eighth
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
