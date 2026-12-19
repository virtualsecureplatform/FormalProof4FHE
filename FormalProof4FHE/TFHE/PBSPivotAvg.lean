module
public import FormalProof4FHE.TFHE.PBSPivotLoss
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Pivot
open Double Triple.Dormant Fiber
open Signed (marksAt mark_list card_codes blocked onList shiftPerm)
set_option exponentiation.threshold 8192

variable (s : Setup stock) (t : Twiddles) (input : ℕ → Cipher)
  (os : List Op) (p o : Op) (r : RowWords)

theorem remains (R : RingTape) (W : SwitchMasks) (u v : Vector)
    (h : Stride.Same u v) :
    selected s t input os p o r W R u = selected s t input os p o r W R v := by
  have ht (k : Fin 2048) : (refTrial s t r u k).state R stock.n =
      (refTrial s t r v k).state R stock.n := (Stride.trace_same s t r R k h).1
  simp only [selected,onList,marksAt,ht]

theorem by_table (h : readsLast o) (hn : os.length+1 ≤ 4210) (R : RingTape) :
    (𝔼 W, flag (blocked s t input os p o (R,W,r))) ≤
      𝔼 W, 𝔼 v, flag (selected s t input os p o r W R v) := by
  rw [average_shift (fun u => shiftPerm s t input os p R r (Stride.coarse u))]
  apply Finset.expect_le_expect
  intro W _
  let F := fun v => flag (selected s t input os p o r W R v)
  let E := Equiv.addLeft (Stride.floor4 (seen s t input os p (R,W,r)))
  refine le_trans ?_ (Fintype.expect_equiv E (fun u => F (E u)) F (fun _ => rfl)).le
  apply Finset.expect_le_expect
  intro u _
  have ht := remains s t input os p o r R W _ _
    (Stride.aligned (seen s t input os p (R,W,r)) u)
  change _ ≤ flag (selected s t input os p o r W R
    (Stride.floor4 (seen s t input os p (R,W,r)) + u))
  rw [← ht]
  exact monoFlag (nudged s t input os p o r h hn R W (Stride.coarse u))

/-- Only the preceding pivot is required. All earlier rows may be
linearly dependent and their observed errors may be correlated. -/
theorem blocked_average (h : readsLast o) (hn : os.length+1 ≤ 4210) :
    (𝔼 R, 𝔼 W, flag (blocked s t input os p o (R,W,r))) ≤ 1/2^56 := by
  refine le_trans (Finset.expect_le_expect fun R _ =>
    by_table s t input os p o r h hn R) ?_
  rw [Finset.expect_comm]
  apply Finset.expect_le Finset.univ_nonempty
  intro W _
  refine (mark_list s t r _ (Fiber.side s t input os o r W) (selection s t input os p r W)
    (card_codes _)).trans (by norm_num)

end Circuit.Pivot
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
