module
public import FormalProof4FHE.TFHE.PBSSignedCommon
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Signed
open Double Triple.Dormant Fiber

set_option exponentiation.threshold 8192

variable (s : Setup stock) (t : Twiddles) (r : RowWords) (reuse : Bool)
  (a : RingTape → Cipher) (j : Fin 2048)

def marksAt (R : RingTape) (u : Vector) :=
  marks (Fiber.response reuse (a R) ((refTrial s t r u j).state R stock.n))

theorem marks_average :
    (𝔼 R, 𝔼 v, 𝔼 u, flag (marksAt s t r reuse a j R u = marksAt s t r reuse a j R v)) ≤
    1/2^5108 := by
  rw [Finset.expect_comm]
  apply Finset.expect_le Finset.univ_nonempty
  intro v _
  rw [Finset.expect_comm]
  refine le_trans ?_ ((Signed.common_bound s t r j j v reuse).trans (by norm_num))
  apply Finset.expect_le_expect
  intro u _
  apply Finset.expect_le_expect
  intro R _
  exact monoFlag fun he => ⟨a R,he⟩

variable {ι : Type} [Fintype ι] (T : RingTape → ι → Fingerprint)

theorem scale_ineq {x y z : ℝ} (hy : 0 < y) (hz : 0 < z)
    (h : 2 * (1/(y*z)) * x ≤ y^2 * (1/(y*z))^2 + 1/z^2) : x ≤ y/z := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * (1/(y*z)))
  exact h.trans (le_of_eq (by field_simp; ring))

theorem scaled {x : ℝ} {n m : ℕ} (hn : n = 4^m)
    (h : 2 * (1/(2^m*2^2554)) * x ≤ n * (1/(2^m*2^2554))^2 + 1/2^5108) :
    x ≤ 2^m/2^2554 := by
  have hc : (n:ℝ) = ((2:ℝ)^m)^2 := by
    rw [hn,Nat.cast_pow,Nat.cast_ofNat,←pow_mul,mul_comm m, pow_mul]
    norm_num
  rw [hc,show (2:ℝ)^5108 = (2^2554)^2 by rw [←pow_mul]] at h
  exact scale_ineq (by positivity) (by positivity) h

/-- The list of targets and the other operand may depend on every
entry of the same ring tape as the newly observed output. -/
theorem mark_cell {m : ℕ} (hn : Fintype.card ι = 4^m) :
    (𝔼 R, 𝔼 u, flag (∃ i, marksAt s t r reuse a j R u = T R i)) ≤ 2^m/2^2554 := by
  apply scaled hn
  rw [Finset.mul_expect]
  refine le_trans (Finset.expect_le_expect fun R _ =>
    list_mass (marksAt s t r reuse a j R) (T R) _ (by positivity)) ?_
  rw [Finset.expect_add_distrib,Fintype.expect_const]
  exact add_le_add_right (marks_average s t r reuse a j) _

def onList (R : RingTape) (u : Vector) :=
  ∃ k i, marksAt s t r reuse a k R u = T R i

theorem mark_list {m : ℕ} (hn : Fintype.card ι = 4^m) :
    (𝔼 R, 𝔼 u, flag (onList s t r reuse a T R u)) ≤ 2^m/2^2543 := by
  refine le_trans (b := 𝔼 R, 𝔼 u, ∑ k, flag (∃ i, marksAt s t r reuse a k R u = T R i)) ?_ ?_
  · exact Finset.expect_le_expect fun _ _ => Finset.expect_le_expect fun _ _ => union_flags _
  simp only [Finset.expect_sum_comm]
  refine (Finset.sum_le_sum (fun k _ => mark_cell s t r reuse a k T hn)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by ring)

end Circuit.Signed
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
