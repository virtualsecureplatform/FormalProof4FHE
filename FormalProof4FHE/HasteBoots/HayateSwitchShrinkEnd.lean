module
public import FormalProof4FHE.HasteBoots.HayateSwitchShrinkDrain

@[expose] public section
/-! Termination, discharge of both iterator exhaustion cases, and the borrowed output. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Finset

namespace Shrink
variable {a : Setup} {j k : Fin 6} {d n : ℕ}

namespace Work
variable (q : Work)
variable (i : ℕ)

theorem term_bits (h : i < q.heap.terms) (n : ℕ) (lt : n ≤ q.d) :
    Path (q.termAt i 0) (7*n) (q.termAt i n) := by
  induction n with
  | zero => exact fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  | succ n ih =>
    rw [Nat.mul_succ]
    exact (ih (Nat.le_of_succ_le lt)).trans (q.term_step i n h lt)

theorem term_end : Path (q.termAt i q.d) 4 (q.termStart (i+1)) := by
  let e := q.termAt i q.d 51 [(99,.absent)]
  have step : Path (q.termAt i q.d) 1 e := by
    intro b
    let m := (q.termAt i q.d).before vm Code.fold b 0
    change Code.Entry.has _ (Code.resume 99 51 (if q.d < q.d then
      some (.present (q.item i q.d),m.write 98 (.iter q.d (q.item i) (q.d+1)))
      else some (.absent,m)))
    rw [ite_eq_right (Nat.lt_irrefl _)]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact step.trans (k := 3) fun _ => ⟨rfl,q.final_term i,rfl,rfl,rfl,rfl,rfl,trivial⟩

def termCost := 7+7*q.d+4

theorem term_rows (ok : q.Fits) (le : i ≤ q.heap.terms) :
    Path (q.termLoop q.geometric 0) (q.termCost*i) (q.termStart i) := by
  induction i with
  | zero =>
    have eq : q.doneTerms 0 = q.geometric := by simp [doneTerms,t]; rfl
    rw [termStart,eq]
    exact fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  | succ i ih =>
    rw [Nat.mul_succ]
    exact (ih (Nat.le_of_succ_le le)).trans
      (((q.term_begin i ok le).trans (q.term_bits i le _ le_rfl)).trans (q.term_end i))

def outputHeap := q.doneTerms q.heap.terms

def finish : Frame := ⟨62,[(0,.absent),(owner,q.updated)],q.outputHeap⟩

theorem leave_terms : Path (q.termStart q.heap.terms) 3 q.finish := by
  let n := q.heap.terms
  let e := q.termLoop q.outputHeap n 34 [(85,.absent)]
  have take : Path (q.termStart n) 1 e := by
    intro b
    let m := (q.termStart n).before vm Code.fold b 0
    change Code.Entry.has _ (Code.resume 85 34 (if n < n then
      some (.present (tRef n),m.write 84 (.iter n tRef (n+1))) else some (.absent,m)))
    rw [ite_eq_right (Nat.lt_irrefl _)]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact take.trans (k := 2) fun _ => ⟨rfl,rfl,rfl,rfl,trivial⟩

def cost := 14+q.powerCost*q.heap.powers+5+q.termCost*q.heap.terms+3

theorem path (ok : q.Fits) : Path q.initial q.cost q.finish :=
  (((q.power_rows _ ok le_rfl).trans (q.enter_terms ok)).trans
    (q.term_rows _ ok le_rfl)).trans q.leave_terms

def input : List V := [.ptr owner,.word q.k,q.point]

def execute := Code.mutate sourceVM Code.fold q.cost q.input q.original q.heap

theorem execute_eq (ok : q.Fits) :
    q.execute = some (.absent,q.updated,q.outputHeap) := by
  let xs := Code.external Code.fold q.input q.original
  have start : q.initial.has (.atBlock 0 (Code.args xs q.heap)) :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  obtain ⟨b,eq⟩ := Code.Entry.restart start
  obtain ⟨c,last⟩ := Code.Entry.restart (q.path ok b)
  rw [execute,sourceVM_eq]
  unfold Code.mutate Code.invoke
  rw [eq,last]
  rfl

end Work

end Shrink

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
