module
public import FormalProof4FHE.TFHE.PBSCascadeFrozen
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Cascade
open Double Triple.Dormant Fiber Priority
variable (a k : ℕ) (s : Setup stock) (t : Twiddles) (input : ℕ → Cipher) (r : RowWords)
    (R : RingTape)
local notation "C" => fun W => prior s t input (R,W,r)

variable (os : List Op) (p o : Op)
local notation "N" => (p::os)
local notation "M" => (os.length+1)
local notation "Wgt" => factor k s t input N
local notation "T" => Priority.rate s t r (Priority.reuse o) (spanSize k M)
open Signed (mobile nudge shiftPerm)

/-- Choose the height after fixing the history. The change of
variables leaves this choice invariant for each summand. -/
theorem current (hk : k ≤ 2586) (h : readsLast o) (W : SwitchMasks) :
    (𝔼 u, flag (stops k s t input N o (nudge s t input os p (R,W,r) (Stride.coarse u)))) ≤
      Real.sqrt (Wgt (R,W,r)) * (T) R := by
  let e := height (prior s t input (R,W,r) N)
  by_cases hh : Signed.clear t s input (R,W,r) N ∧ k ≤ e
  · have hv : Wgt (R,W,r) = shrink k e := by rw [factor,flag_true hh.1,one_mul]
    have hx : 0 ≤ shrink k e := by unfold shrink;positivity
    rw [hv,←rescale _ _ _ _ _ _ _ hx,←span k e M hk hh.2]
    refine le_trans ?_ (per_table s t input os p o r R (tall (min e 2586) M (by omega)) h
      (by unfold spanSize;positivity) W)
    refine Finset.expect_le_expect fun u _ => monoFlag ?_
    intro hs
    refine covers k s t input os p o _ hs ?_
    rw [Priority.frozen]
    exact min_le_left _ _
  refine Finset.expect_le Finset.univ_nonempty fun u _ => ?_
  have hu : ¬stops k s t input N o (nudge s t input os p (R,W,r) (Stride.coarse u)) :=
    fun hs => hh (advance_bound k s t input r R os p o W _ hs)
  rw [flag_false hu]
  exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem outer (hk : k ≤ 2586) (h : readsLast o) :
    (𝔼 W, flag (stops k s t input N o (R,W,r))) ≤
      (𝔼 W, Real.sqrt (Wgt (R,W,r))) * (T) R := by
  rw [average_shift (fun u => shiftPerm s t input os p R r (Stride.coarse u)),Finset.expect_mul]
  exact Finset.expect_le_expect fun W _ => current k s t input r R os p o hk h W
end Circuit.Cascade
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
