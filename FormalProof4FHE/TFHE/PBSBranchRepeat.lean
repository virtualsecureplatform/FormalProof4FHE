module
public import FormalProof4FHE.TFHE.PBSBranchRisk
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Branch
open Double Triple.Dormant Fiber Slide

set_option exponentiation.threshold 8192
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

open Circuit.Radius (missed)
variable {d : ℕ}

theorem replay (os : List Op) (v : Batch (n+1)) (h : ¬ missed bits t d v os)
    (b : Bool) (x : Cipher)
    (hx : (b,code (secret v.1) t v.2.2 x) ∈ history (secret v.1) t v.2.2
      (Shared.Circuit.source bits) (Circuit.inputs bits v.1 v.2.1) os) :
    Aggregate.close (secret v.1) d (responseAt (secret v.1) t v.2.2 x) b := by
  induction os with
  | nil => simp [history] at hx
  | cons o os ih =>
    rw [history,List.mem_cons] at hx
    rcases hx with he|he
    · obtain ⟨hb,hc⟩ := Prod.mk.inj he
      rw [hb,same_response _ _ _ _ _ hc,←response_eq]
      exact Radius.earlier bits t v _ h 0 (by simp)
    exact ih (not_or.mp h).1 he

def unseen (os : List Op) (o : Op) (v : Batch (n+1)) :=
  let s := secret v.1
  let f := Circuit.inputs bits v.1 v.2.1
  let p := Shared.Circuit.source bits
  (logic p (o::os) 0,code s t v.2.2 (request s t f v.2.2 os o)) ∉ history s t v.2.2 p f os

theorem novel (os : List Op) (o : Op) (v : Batch (n+1)) (hp : ¬ missed bits t d v os)
    (hf : FourStep.miss d bits t os o v) : unseen bits t os o v := by
  intro h
  apply hf.2.2
  unfold Coupled.accurate
  rw [response_eq]
  exact replay bits t os _ hp _ _ h

end Circuit.Branch
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
