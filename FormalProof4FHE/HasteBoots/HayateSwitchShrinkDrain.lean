module
public import FormalProof4FHE.HasteBoots.HayateSwitchShrinkTerms

@[expose] public section
/-! Trace through the remaining slice, Vec::drain and the zipped mutable loop. -/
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
variable (i j : ℕ)

theorem take_term (h : i < q.heap.terms) :
    Path (q.termStart i) 1 (q.termNext i) := by
  intro b
  let m := (q.termStart i).before vm Code.fold b 0
  change Code.Entry.has _ (Code.resume 85 34 (if i < q.heap.terms then
    some (.present (tRef i),m.write 84 (.iter q.heap.terms tRef (i+1))) else some (.absent,m)))
  rw [ite_eq_left h]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem drain_term (ok : q.Fits) (h : i < q.heap.terms) :
    Path (q.termNext i) 3 (q.termDrain i) := by
  intro b
  let m := (q.termNext i).before vm Code.fold b 2
  let u := (q.doneTerms i).tensor i
  have len : u.len = q.m+q.d := by rw [show u = _ from q.next_term i]; exact ok.factors i h
  change Code.Entry.has _ (Code.resume 94 42
    (if owner = owner ∧ i < q.heap.terms ∧ q.m ≤ u.len then
      some (drained u q.m 0,{m with state := (q.doneTerms i).retain i q.m}) else none))
  rw [ite_eq_left ⟨rfl,h,by omega⟩,q.retain_eq,drained,len,Nat.add_sub_cancel_left,
    show u = _ from q.next_term i]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem term_begin (ok : q.Fits) (h : i < q.heap.terms) :
    Path (q.termStart i) 7 (q.termAt i 0) := by
  let e := q.termLoop (q.contracting i 0) (i+1) 44
    [(89,tRef i),(91,.iter q.d (q.item i) 0)]
  have zip : Path (q.termDrain i) 1 e := by
    intro b
    let m := (q.termDrain i).before vm Code.fold b 0
    change Code.Entry.has _ (Code.resume 91 44
      (some (.iter (min q.d q.d) (q.item i) 0,m)))
    rw [min_self]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact (((q.take_term i h).trans (q.drain_term i ok h)).trans zip).trans (k := 2)
    fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩


theorem term_more (lt : j < q.d) : Path (q.termAt i j) 1 (q.termTake i j) := by
  intro b
  let m := (q.termAt i j).before vm Code.fold b 0
  change Code.Entry.has _ (Code.resume 99 51 (if j < q.d then
    some (.present (q.item i j),m.write 98 (.iter q.d (q.item i) (j+1))) else some (.absent,m)))
  rw [ite_eq_left lt]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem term_step (h : i < q.heap.terms) (lt : j < q.d) :
    Path (q.termAt i j) 7 (q.termAt i (j+1)) := by
  have step : Path (q.termTake i j) 5 (q.termAt i (j+1) 61) := by
    intro b
    let m := (q.termTake i j).before vm Code.fold b 4
    change Code.Entry.has _ (Code.resume 106 61
      (if owner = owner ∧ i < q.heap.terms then
        some (.empty,{m with state := (q.contracting i j).scaleTensor i (q.linear i j)})
      else none))
    rw [ite_eq_left ⟨rfl,h⟩,q.next_factor]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact ((q.term_more i j lt).trans step).trans (k := 1) fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Work

end Shrink

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
