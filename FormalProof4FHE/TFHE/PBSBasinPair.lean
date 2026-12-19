module
public import FormalProof4FHE.TFHE.PBSBasinVolume
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Basin
open Triple.Dormant Double Fiber Coincide
set_option exponentiation.threshold 18000
open Merge (representative)
variable (s : Setup stock) (r : RowWords) (t : Twiddles) (i j : Fin 2048)
theorem per_pair (v : Bins) :
    (𝔼 u, 𝔼 R, 𝔼 W, flag (meets s r t i j (representative v) (representative u) R W)) ≤
      1/2^6930 + 1/2^7217 + price v := by
  let p := fun u => refTrial s t r (representative u) i
  let q := refTrial s t r (representative v) j
  have he (u : Bins) (R : RingTape) :
      (𝔼 W, flag (meets s r t i j (representative v) (representative u) R W)) ≤
        1/2^6930 + flag (matchEvent (p u) q true R) * (1/2^6300) +
          flag (box (diffMask (p u) q R stock.n)) := by
    refine (Coincide.split (withRing s R) r ((p u).state R stock.n) (q.state R stock.n)).trans ?_
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (monoFlag fun h => ⟨0,h⟩) (by positivity))) le_rfl
  refine (Finset.expect_le_expect fun u _ => Finset.expect_le_expect fun R _ => he u R).trans ?_
  simp only [Finset.expect_add_distrib,Fintype.expect_const,← Finset.expect_mul]
  refine (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (parity s t r i j (representative v)) (by positivity)))
      (window s t r i j v)).trans ?_
  rw [add_comm (price v),← add_assoc]
  exact add_le_add (by norm_num) le_rfl

def cap : ℝ := 1/2^6930 + 1/2^7217 + 3/2^6931

theorem pair :
    (𝔼 v, 𝔼 u, 𝔼 R, 𝔼 W, flag (meets s r t i j (representative v) (representative u) R W)) ≤
      cap := by
  refine (Finset.expect_le_expect fun v _ => per_pair s r t i j v).trans ?_
  rw [Finset.expect_add_distrib,Fintype.expect_const]
  exact add_le_add le_rfl average
end Circuit.Basin
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
