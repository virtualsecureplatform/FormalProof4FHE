module
public import FormalProof4FHE.TFHE.PBSStarInterpret
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Star
open Double Triple.Dormant Fiber Slide Cross
variable {n : ℕ} (os : List Op) (o : Op) (k : Secret) (t : Twiddles)
  (R : RingTape) (r : RowWords) (b : Fin (n+1) → Bool) (e : Fin (n+1) → Word)

def target (m : MasksIn (n+1)) (u : Vector) :=
  ∃ j, Star.bad (graph n (o::os)) (prepend (extra (Layer.output (secret k) t r u j R)) m)

theorem target_mean (h : accepts n os o) (u : Vector) :
    (𝔼 m : MasksIn (n+1), flag (target os o k t R r m u)) ≤ 1/2^50 := by
  have hl : (graph n (o::os)).length ≤ 1083 := by rw [length_graph];exact Nat.succ_le_succ h.2.1
  refine (Four.sum_bound (fun j m => Star.bad (graph n (o::os))
    (prepend (extra (Layer.output (secret k) t r u j R)) m))
    (fun j => Star.bad_bound _ _ (sorted_graph _ _) hl)).trans ?_
  rw [Fintype.card_fin]
  norm_num

theorem read (h : accepts n os o) (m : MasksIn (n+1)) (W : SwitchMasks)
    (hl : Slide.loss b t os o (k,(m,e),R,W,r)) :
    target os o k t R r m (seen (secret k) t (Circuit.inputs b k (m,e)) [] (anchor os) (R,W,r)) := by
  obtain ⟨j,hj⟩ := Fiber.projected (secret k) t (Circuit.inputs b k (m,e)) [] (anchor os) (R,W,r)
  refine ⟨j,?_⟩
  let x := Layer.output (secret k) t r
    (seen (secret k) t (Circuit.inputs b k (m,e)) [] (anchor os) (R,W,r)) j R
  have hp : represents b k t m e (R,W,r) x (o::os) := by
    intro _
    rw [anchor,ite_eq_right h.1]
    exact hj
  have hg := Star.present b k t m e (R,W,r) x os (fun _ => hj) h.2.2.1.2.2
  have hb := Star.present b k t m e (R,W,r) x (o::os) hp h.2.2.1
  have hi : History.independent (prior (secret k) t (Circuit.inputs b k (m,e)) (R,W,r) os) :=
    not_not.mp hl.1
  have hf : ¬ History.independent (prior (secret k) t (Circuit.inputs b k (m,e)) (R,W,r) (o::os)) := hl.2
  rw [hg] at hi
  rw [hb] at hf
  exact Star.detect (secret k) b e x m _ _ h.2.2.2.1 h.2.2.2.2 hi hf
end Circuit.Star
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
