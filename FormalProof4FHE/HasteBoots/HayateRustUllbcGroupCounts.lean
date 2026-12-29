module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcGroupSites

@[expose] public section
/-!
# Read the two slice lengths from the exact Rust assignment phases
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcGroupCounts

open HayateRustSource
open HayateRustMir (Instruction SiteRef Poll)
open HayateRustUllbc (BasicBlock)
open HayateRustUllbcPhases (instructions phases Phase)
open HayateRustUllbcConditions (source source_mem)
open HayateRustUllbcGroupLayout (worker)
open HayateRustUllbcGroupRoute (route)
open HayateRustUllbcTableState (noTrailer)
open HayateRustReturnValues (target)
open HayateRustMir (Register)
open HayateRustUllbcHeap (Heap Datum)
open HayateRustUllbcCall (Service)
open HayateRustUllbcDriver (Next)
open HayateRustUllbcCapture (Write Segment collect)
open HayateRustUllbcBlock (beforeExit tick)
open HayateRustUllbcExit (Dispose leave checked asserted)
open HayateRustUllbcGuardTail (reading)
open HayateRustUllbcSlotEffects (instruction)
open HayateRustUllbcGroupRoute (Witness)
open HayateRustUllbcGroupSlice (firstBlock)
open HayateRustUllbcGroupSelect (bound)
open HayateRustUllbcRvalue (step)
open HayateRustUllbc (Step)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {bb : BasicBlock} {op : Instruction} {j k d : Nat}
    {ref job : SiteRef} {how : Poll} {ph : Phase}
variable {S : Type} {w : Witness} {lib : Service} {mem post last out : Heap}
    {cleanup : Dispose} {pc : Option Nat} {xs : List Write}
    {r : Next S} {seg : Segment} {st : Step}
theorem final_step (ok : collect lib [⟨[],.localStep st⟩] post = some (xs,last)) :
    step post st = some last := by
  obtain ⟨next,_,first,rest,_⟩ := HayateRustUllbcCapture.first ok
  cases rest
  exact first

/-- The second-to-last assignment is the length read. The comparison
    and its assertion cannot change that register. -/
theorem groups
    (tail : collect lib ((phases worker firstBlock).drop 24) post = some (xs,last))
    (go : leave cleanup (checked worker) (beforeExit worker firstBlock last) firstBlock.exit =
      some (pc,out)) : out (.localSlot 11) = post (.localSlot 11) := by
  let cmp := firstBlock.body[24]'(by decide +kernel)
  have seq : (phases worker firstBlock).drop 24 = [⟨[],.localStep cmp⟩] := rfl
  rw [seq] at tail
  have e : firstBlock.exit = .check (.move (.slot 12 2098)) true
      (.bounds (.move (.slot 11 827)) (.copy (.slot 9 827))) 2 1 := rfl
  rw [e] at go
  exact (reading (d := 11) (by decide +kernel) (asserted go).2).trans
    (instruction (by decide +kernel) (final_step tail))

theorem paths
    (tail : collect lib ((phases worker bound).drop 8) post = some (xs,last))
    (go : leave cleanup (checked worker) (beforeExit worker bound last) bound.exit =
      some (pc,out)) : out (.localSlot 41) = post (.localSlot 41) := by
  let cmp := bound.body[9]'(by decide +kernel)
  have seq : (phases worker bound).drop 8 = [⟨[],.localStep cmp⟩] := rfl
  rw [seq] at tail
  have e : bound.exit = .check (.move (.slot 42 2098)) true
      (.bounds (.move (.slot 43 827)) (.copy (.slot 41 827))) 19 15 := rfl
  rw [e] at go
  exact (reading (d := 41) (by decide +kernel) (asserted go).2).trans
    (instruction (by decide +kernel) (final_step tail))
def countAt (w : Witness) (j k : Nat) :=
  if j = 0 ∧ k = 23 then w.layout.ng
  else if j = 16 ∧ k = 7 then w.layout.np else 0

theorem value {rhs : HayateRustMir.Rhs} (hit : source worker bb.number = some bb)
    (seen : w.observed bb.number mem r)
    (tail : collect lib ((phases worker bb).drop (k+1)) post = some (xs,last))
    (go : leave cleanup (checked worker) (beforeExit worker bb last) bb.exit =
      some (pc,r.heap))
    (pos : (instructions worker bb)[k]? = some (.put d rhs))
    (atCount : bb.number = 0 ∧ k = 23 ∨ bb.number = 16 ∧ k = 7) :
    post (.localSlot d) = .bits (countAt w bb.number k) := by
  rcases atCount with ⟨j,rfl⟩|⟨j,rfl⟩
  · rw [j] at hit
    have eq : source worker 0 = some firstBlock := rfl
    cases eq.symm.trans hit
    have here : (instructions worker firstBlock)[23]? = some (.put 11 .any) := rfl
    cases here.symm.trans pos
    exact (groups tail go).symm.trans seen
  rw [j] at hit
  have eq : source worker 16 = some bound := rfl
  cases eq.symm.trans hit
  have here : (instructions worker bound)[7]? = some (.put 41 .any) := rfl
  cases here.symm.trans pos
  exact (paths tail go).symm.trans seen
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcGroupCounts
