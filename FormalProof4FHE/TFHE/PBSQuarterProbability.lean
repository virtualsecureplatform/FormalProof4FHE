module
public import FormalProof4FHE.TFHE.PBSQuarterAbsorb
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Quarter
open Double Triple.Dormant Transcript Harmonic
variable {n : ℕ} (rows : RowLaws stock) (bits : Fin (n+1) → Bool) (t : Twiddles)
variable (b m h : ℕ) (os : List Op)
open Sparse (issued risk small later earlier)
set_option exponentiation.threshold 18000

local notation "G" => List.length os
local notation "P" => Measure.real (stockLaw rows (n+1)) (Set.ofPred (Tilt.failure bits t 72 os))

def residualRisk := Hybrid.mean rows fun a : Hybrid.Base n =>
  let J := Sparse.issued t a.1 (Hybrid.input bits a) os.reverse
  𝔼 u, flag (good (J u) ∧ heavy (J u))

theorem price_le (hn : G ≤ 5517) :
    balance rows bits t os ≤ residualRisk rows bits t os + 1/2^45 := by
  unfold balance residualRisk
  conv_rhs => rhs;rw [←Logged.normalized rows n (1/2^45)]
  rw [←Hybrid.mean_add]
  refine Hybrid.mean_le rows fun a => ?_
  exact absorb (Logged.setup a.1) (Logged.errors a.1)
    (Logged.plan t a.1 (Hybrid.input bits a) os.reverse)
    (selected t 72 a.1 (Hybrid.source bits) (Hybrid.input bits a) os)
    (Logged.prior t a.1 (Hybrid.input bits a) os.reverse) (by simpa) (fun _ h => h.2)

theorem probability (hl : Fiber.linked os) (hn : G ≤ 5517) :
    P ≤ residualRisk rows bits t os + G * (1/2^41) := by
  rcases Nat.eq_zero_or_pos G with hg|hg
  · have hz : 0 ≤ residualRisk rows bits t os := by
      unfold residualRisk Hybrid.mean
      exact Finset.sum_nonneg fun _ _ => mul_nonneg measureReal_nonneg
        (Finset.expect_nonneg fun _ _ => flag_nonneg _)
    have he : Set.ofPred (Tilt.failure bits t 72 os) = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ h => by
        obtain ⟨j,hj,_⟩ := h
        omega
    rw [he,measureReal_empty,hg,Nat.cast_zero,zero_mul,add_zero]
    exact hz
  have he : (1:ℝ) ≤ G := by exact_mod_cast hg
  linarith only [paidRisk rows bits t os hl hn,price_le rows bits t os hn,he]
end Circuit.Quarter
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
