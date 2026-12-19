module
public import FormalProof4FHE.TFHE.PBSSlideTrace
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Slide
open Double Triple.Dormant Fiber

variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

def frontier (os : List Op) (o : Op) : Prop := ready os o.1 ∨ ready os o.2

instance frontierDec (os : List Op) (o : Op) : Decidable (frontier os o) := by
  rw [frontier]
  exact instDecidableOr

def loss (os : List Op) (o : Op) (v : Batch (n+1)) :=
  ¬ broke bits t os v ∧ broke bits t (o::os) v

theorem step_loss {xs ys : List Op} {i : ℕ} {p : Op}
    (h : matchesAt xs (p::ys) i) (o : Op) (v : Batch (n+1)) (hv : loss bits t xs o v) :
    stepLoss bits t ys p (relocate i o) v := by
  let f := Circuit.inputs bits v.1 v.2.1
  let s := secret v.1
  let w := v.2.2
  have hp := h.2 s t f w
  have ht := permute hp (not_not.mp (show ¬ ¬ History.independent _ from hv.1))
  rw [prior,History.independent] at ht
  refine ⟨ht.1,fun hm => hv.2 ?_⟩
  rw [prior,History.independent]
  have hh : Free ⟨prior s t f w (p::ys),request s t f w (p::ys) (relocate i o)⟩ := hm
  rw [request_eq h] at hh
  exact ⟨subfree hh fun c hc => hp.mem_iff.mp hc,not_not.mp hv.1⟩

theorem frontier_bound (os : List Op) (o : Op) (h : frontier os o) (hn : os.length ≤ 846) :
    (stockLaw rows (n+1)).real (Set.ofPred (loss bits t os o)) ≤ 1/2^50 := by
  have hh : ∃ i, ready os i ∧ readsLast (relocate i o) := by
    rcases h with hx|hy
    · exact ⟨_,hx,.inl (by simp [relocate,liftIndex])⟩
    exact ⟨_,hy,.inr (by simp [relocate,liftIndex])⟩
  obtain ⟨i,hr,ht⟩ := hh
  obtain ⟨p,ys,hp,hl⟩ := pull os i hr
  exact (measureReal_mono (fun v hv => step_loss bits t hp o v hv)).trans
    (Fiber.step_bound bits rows t ys p _ ht (hl.le.trans hn))

end Circuit.Slide
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
