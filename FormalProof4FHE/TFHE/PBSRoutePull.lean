module
public import FormalProof4FHE.TFHE.PBSRouteSource
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Route
open Double Triple.Dormant Fiber Slide Coupled

/-- Put a selected, unconsumed instruction last, adjusting its register
numbers and all intervening instructions. Only used in the proof. -/
def pullAt : List Op → ℕ → Op × List Op
  | [],_ => ((0,0),[])
  | o::os,0 => (o,os)
  | o::os,i+1 =>
    let r := pullAt os i
    (bump r.1,(Slide.skip i o.1,Slide.skip i o.2)::r.2)

theorem pull_spec (xs : List Op) (i : ℕ) (h : Slide.ready xs i) :
    matchesAt xs ((pullAt xs i).1::(pullAt xs i).2) i ∧ (pullAt xs i).2.length+1 = xs.length := by
  induction xs generalizing i with
  | nil => exact False.elim h
  | cons o xs ih =>
    cases i with
    | zero =>
      refine ⟨⟨?_,fun _ _ _ _ => List.Perm.refl _⟩,rfl⟩
      intro f j
      rw [show liftIndex 0 j = j by simp only [liftIndex,Slide.skip];split_ifs <;> omega]
      rfl
    | succ i =>
      obtain ⟨hx,hy,hr⟩ := h
      obtain ⟨hm,hl⟩ := ih i hr
      exact ⟨Slide.next o _ xs _ i hx hy hm,by simp only [pullAt,List.length_cons,hl]⟩

set_option exponentiation.threshold 1024
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem via {xs ys : List Op} {i : ℕ} {p : Op}
    (h : matchesAt xs (p::ys) i) (o : Op) (v : Batch (n+1)) (hv : stuck bits t xs o v) :
    stuck bits t ys p v ∨ stepLoss bits t ys p (relocate i o) v := by
  apply or_iff_not_imp_left.mpr
  intro hn
  let f := Circuit.inputs bits v.1 v.2.1
  let s := secret v.1
  let w := v.2.2
  refine ⟨not_not.mp hn,fun hm => hv ?_⟩
  have hh : Free ⟨prior s t f w (p::ys),request s t f w (p::ys) (relocate i o)⟩ := hm
  rw [request_eq h] at hh
  exact subfree hh fun c hc => (h.2 s t f w).mem_iff.mp hc

theorem via_bound (os : List Op) (o : Op) (i : ℕ) (hi : Slide.ready os i)
    (ho : readsLast (relocate i o)) (hn : os.length ≤ 846) :
    (stockLaw rows (n+1)).real (Set.ofPred (stuck bits t os o)) ≤
      (stockLaw rows (n+1)).real (Set.ofPred (stuck bits t (pullAt os i).2 (pullAt os i).1)) +
        1/2^50 := by
  obtain ⟨hp,hl⟩ := pull_spec os i hi
  exact (measureReal_mono (fun v hv => via bits t hp o v hv)).trans
    ((measureReal_union_le _ _).trans
      (add_le_add le_rfl (Fiber.step_bound bits rows t _ _ _ ho (hl.le.trans hn))))

end Circuit.Route
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
