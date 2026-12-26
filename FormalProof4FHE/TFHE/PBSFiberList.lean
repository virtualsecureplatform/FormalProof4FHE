module
public import FormalProof4FHE.TFHE.PBSFiberMass
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Fiber
open Double Triple.Dormant

set_option exponentiation.threshold 1024

variable (s : Setup stock) (t : Twiddles) (r : RowWords) (reuse : Bool)
  (a : RingTape → Cipher) (j : Fin 2048)

def bitsAt (R : RingTape) (u : Vector) :=
  pattern (response reuse (a R) ((refTrial s t r u j).state R stock.n))

theorem collision_average :
    (𝔼 R, 𝔼 v, 𝔼 u, flag (bitsAt s t r reuse a j R u = bitsAt s t r reuse a j R v)) ≤
    1/2^968 := by
  rw [Finset.expect_comm]
  apply Finset.expect_le Finset.univ_nonempty
  intro v _
  rw [Finset.expect_comm]
  refine le_trans ?_ (Fiber.common_bound s t r j j v reuse)
  apply Finset.expect_le_expect
  intro u _
  apply Finset.expect_le_expect
  intro R _
  exact monoFlag fun he => ⟨a R,he⟩

variable {ι : Type} [Fintype ι] (T : RingTape → ι → Pattern)

private theorem scaled {x : ℝ} {n : ℕ} (hn : n ≤ 2^846)
    (h : 2 * (1 / 2^907) * x ≤ n * (1 / 2^907)^2 + 1/2^968) : x ≤ 1/2^61 := by
  have hc : (n:ℝ) ≤ 2^846 := by exact_mod_cast hn
  linarith

/-- The list of targets and the other operand may depend on every
entry of the same ring tape as the newly observed output. -/
theorem cell_bound (hn : Fintype.card ι ≤ 2^846) :
    (𝔼 R, 𝔼 u, flag (∃ i, bitsAt s t r reuse a j R u = T R i)) ≤ 1/2^61 := by
  apply scaled hn
  rw [Finset.mul_expect]
  refine le_trans (Finset.expect_le_expect fun R _ =>
    list_mass (bitsAt s t r reuse a j R) (T R) _ (by norm_num)) ?_
  rw [Finset.expect_add_distrib,Fintype.expect_const]
  exact add_le_add_right (collision_average s t r reuse a j) _

def inList (R : RingTape) (u : Vector) :=
  ∃ k i, bitsAt s t r reuse a k R u = T R i

theorem list_bound (hn : Fintype.card ι ≤ 2^846) :
    (𝔼 R, 𝔼 u, flag (inList s t r reuse a T R u)) ≤ 1/2^50 := by
  refine le_trans (b := 𝔼 R, 𝔼 u, ∑ k, flag (∃ i, bitsAt s t r reuse a k R u = T R i)) ?_ ?_
  · exact Finset.expect_le_expect fun _ _ => Finset.expect_le_expect fun _ _ => union_flags _
  simp only [Finset.expect_sum_comm]
  refine (Finset.sum_le_sum (fun k _ => cell_bound s t r reuse a k T hn)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num

end Circuit.Fiber
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
