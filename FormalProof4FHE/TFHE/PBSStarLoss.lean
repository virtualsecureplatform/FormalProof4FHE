module
public import FormalProof4FHE.TFHE.PBSStarRead
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Star
open Double Triple.Dormant Fiber Slide Cross
variable {n : ℕ} (os : List Op) (o : Op) (b : Fin (n+1) → Bool) (t : Twiddles)
  (k : Secret) (e : Fin (n+1) → Word) (r : RowWords) (R : RingTape)

set_option maxHeartbeats 140000 in
theorem by_table (h : accepts n os o) (m : MasksIn (n+1)) :
    (𝔼 W, flag (Slide.loss b t os o (k,(m,e),R,W,r))) ≤
      𝔼 v, flag (target os o k t R r m v) := by
  let input := Circuit.inputs b k (m,e)
  let p := anchor os
  let s := secret k
  rw [average_shift (tablePerm s t input [] p R r)]
  apply Finset.expect_le Finset.univ_nonempty
  intro W _
  let F := fun v => flag (target os o k t R r m v)
  let E := Equiv.addLeft (seen s t input [] p (R,W,r))
  refine le_trans ?_ (Fintype.expect_equiv E (fun u => F (E u)) F (fun _ => rfl)).le
  apply Finset.expect_le_expect
  intro u _
  apply monoFlag
  intro hl
  let w := turn s t input [] p (R,W,r) u
  have hi : History.independent (prior s t input w os) := not_not.mp hl.1
  have hp : pivot s t input (R,W,r) [] p := by
    have hv : Free (plan s t input w [] p) := anchor_free s t input w os h.1 hi
    unfold w Fiber.turn at hv
    rw [plan_fixed] at hv
    exact hv
  have ht : target os o k t R r m (seen s t input [] p w) :=
    Star.read os o k t R r b e h m (tablePerm s t input [] p R r u W) hl
  rwa [show w = turn s t input [] p (R,W,r) u from rfl,seen_move _ _ _ _ _ _ _ hp] at ht

theorem mean (h : accepts n os o) :
    (𝔼 m, 𝔼 W, flag (Slide.loss b t os o (k,(m,e),R,W,r))) ≤ 1/2^50 := by
  refine le_trans (Finset.expect_le_expect (fun m _ => by_table os o b t k e r R h m)) ?_
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty (fun u _ => target_mean os o k t R r h u)

theorem step_bound (rows : RowLaws stock) (h : accepts n os o) :
    (stockLaw rows (n+1)).real (Set.ofPred (Slide.loss b t os o)) ≤ 1/2^50 := by
  apply Gates.average _ _ (by norm_num)
  intro q
  rw [← (Layer.reordered rows (n+1)).measureReal_eq (p := fun z => Slide.loss b t os o (q,z))
    ((Set.to_countable _).measurableSet)]
  apply Gates.average _ _ (by norm_num)
  rintro ⟨d,x⟩
  rw [uniform_mean,← Finset.univ_product_univ,Finset.expect_product]
  have hu := Finset.expect_le Finset.univ_nonempty (fun T _ => mean os o b t q d x T h)
  rw [Finset.expect_comm] at hu
  refine le_trans ?_ hu
  apply Finset.expect_le_expect
  intro m _
  rw [← Finset.univ_product_univ,Finset.expect_product]
  exact le_rfl
end Circuit.Star
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
