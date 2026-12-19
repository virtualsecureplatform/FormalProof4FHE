module
public import FormalProof4FHE.TFHE.PBSBranchFirst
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

open Route (pullAt pull_spec)

theorem via {xs ys : List Op} {i : ℕ} {p : Op}
    (h : matchesAt xs (p::ys) i) (o : Op) (v : Batch (n+1)) (hv : locked bits t xs o v) :
    locked bits t ys p v ∨ Signed.obstructed bits t ys p (relocate i o) v := by
  apply or_iff_not_imp_left.mpr
  intro hn
  let f := Circuit.inputs bits v.1 v.2.1
  let s := secret v.1
  let w := v.2.2
  refine ⟨not_not.mp hn,fun hm => hv ?_⟩
  have hh : Stride.Shiftable ⟨prior s t f w (p::ys),
      request s t f w (p::ys) (relocate i o)⟩ := hm
  rw [request_eq h] at hh
  obtain ⟨d,hd,he⟩ := hh
  exact ⟨d,fun c hc => hd c ((h.2 s t f w).mem_iff.mp hc),he⟩

theorem via_bound (os : List Op) (o : Op) (i : ℕ) (hi : Slide.ready os i)
    (ho : readsLast (relocate i o)) :
    (stockLaw rows (n+1)).real (Set.ofPred (locked bits t os o)) ≤
      (stockLaw rows (n+1)).real (Set.ofPred (locked bits t (pullAt os i).2 (pullAt os i).1)) +
        2^os.length/2^2543 := by
  obtain ⟨hp,hl⟩ := pull_spec os i hi
  have hh := Signed.block_bound bits rows t (pullAt os i).2 (pullAt os i).1 _ ho
  rw [hl] at hh
  exact (measureReal_mono (fun v hv => via bits t hp o v hv)).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl hh))

def budget (k : ℕ) : ℝ := 1/2^119 + 2^k/2^2543

theorem seek_bound (fuel : ℕ) (os : List Op) (o : Op)
    (hn : os.length ≤ 2501) (hc : Route.seek n fuel os o < 4096) :
    (stockLaw rows (n+1)).real (Set.ofPred (locked bits t os o)) ≤ budget (os.length+1) := by
  induction fuel generalizing os o with
  | zero => exact False.elim (Nat.lt_irrefl _ hc)
  | succ fuel ih =>
    rw [Route.seek] at hc
    split at hc
    next hr =>
      exact (source_bound bits rows t os o hr hn).trans
        (le_add_of_nonneg_right (by positivity))
    next =>
      let leg := fun i =>
        if Slide.ready os i then Route.seek n fuel (pullAt os i).2 (pullAt os i).1 else 4096
      have step (i : ℕ) (hi : readsLast (relocate i o)) (hk : leg i < 4096) :
          (stockLaw rows (n+1)).real (Set.ofPred (locked bits t os o)) ≤ budget (os.length+1) := by
        unfold leg at hk
        split at hk
        next h =>
          have hl := (pull_spec os i h).2
          have hh := ih (pullAt os i).2 (pullAt os i).1 (by omega) hk
          rw [hl] at hh
          refine (via_bound bits rows t os o i h hi).trans ((add_le_add hh le_rfl).trans ?_)
          unfold budget
          rw [pow_succ (2:ℝ) os.length]
          exact le_of_eq (by ring)
        omega
      change min (leg o.1) (leg o.2) + 1 < 4096 at hc
      rcases min_lt_iff.mp (show min (leg o.1) (leg o.2) < 4096 by omega) with ha|hb
      · exact step _ (.inl (by simp [relocate,liftIndex])) ha
      exact step _ (.inr (by simp [relocate,liftIndex])) hb

end Circuit.Branch
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
