module
public import FormalProof4FHE.TFHE.PBSSparseHorizon
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Sparse
open Double Triple.Dormant Transcript
variable {n : ℕ} (rows : RowLaws stock) (bits : Fin (n+1) → Bool) (t : Twiddles)
variable (bs : List Op) (b m h : ℕ)
set_option exponentiation.threshold 18000

variable (k : Response.Fixed) (v : Hybrid.Bits) (f : Hybrid.Registers)

theorem initial (u : Fin bs.length → Vector)
    (hh : Logged.safe t 42 k v f bs (Logged.sample t k f bs u)) :
    ∀ j : Fin bs.length, j.val = 0 → active (issued t k f bs u j) := by
  intro j hj
  cases bs with
  | nil => exact Fin.elim0 j
  | cons o bs =>
    rw [show j = 0 from Fin.ext hj,head]
    rw [Logged.safe] at hh
    exact hh.1.1

theorem partition (u : Fin bs.length → Vector) :
    flag (small (issued t k f bs u) b) +
        flag (Logged.safe t 42 k v f bs (Logged.sample t k f bs u)) ≤
      1 + flag (later (issued t k f bs u) b) := by
  by_cases hh : Logged.safe t 42 k v f bs (Logged.sample t k f bs u)
  · rw [flag_true hh,add_comm]
    exact add_le_add le_rfl (monoFlag fun h => separate b h (initial t bs k v f u hh))
  rw [flag_false hh,add_zero]
  refine le_trans (b := 1) ?_ (le_add_of_nonneg_right (flag_nonneg _))
  unfold flag;split <;> norm_num

theorem whole (hl : Fiber.linked bs.reverse)
    (hc : ∀ j : Fin bs.length, (earlier j b).card ≤ 2^Pair.room m) :
    (𝔼 u, flag (small (issued t k f bs u) b)) ≤
      (1 - Hybrid.weight t 42 k v f bs.reverse (fun _ => 1)) +
        bs.length * rate (secret k.1) t k.2.2 k.2.1 m := by
  have he := Finset.expect_le_expect (s := Finset.univ)
    (fun u _ => partition t bs b k v f u)
  rw [Finset.expect_add_distrib,Finset.expect_add_distrib,Fintype.expect_const,
    Logged.survival] at he
  linarith only [he,run t k f bs b m hl hc]
end Circuit.Sparse
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
