module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcGroupCounts

@[expose] public section
/-!
# Reduce successful Rust worker branches to six register observations
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcGroupTests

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
open HayateRustUllbcBranchReads (Agrees read_slot return_tag)
open HayateRustUllbcGroupUnwrap (continued)
open HayateRustUllbcCallbackFrame (overwrite)
open HayateRustUllbcGroupSelect (select hashes branch switch payload checkPath testPath finish done)
open HayateRustUllbcCapture (capture captured)
open HayateRustUllbc (Operand End)
open HayateRustUllbcGroupLayout (top)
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
variable {tags reg : Register} {e : End} {x : Operand} {n : Nat}
/-- All control reads on the successful route. Both bounds checks
    read raw registers. The two result tests and vote use the tag view. -/
def Required (j : Nat) (reg tags : Register) : Prop :=
  match j with
  | 0 => reg 12 = 1
  | 8 => tags 25 = 0
  | 9 => tags 55 = 0
  | 16 => reg 42 = 1
  | 21 => tags 29 = 1
  | 24 => tags 0 = 0
  | _ => True

theorem switch_read (load : mem (.localSlot 14) = continued w.outputs)
    (ran : collect lib (phases worker switch) mem = some (xs,last)) :
    beforeExit worker switch last (.localSlot 25) = .bits 0 := by
  rw [← overwrite load] at ran
  have h := congrArg (fun z => z.map fun p => beforeExit worker switch p.2 (.localSlot 25)) ran
  exact (Option.some.inj h).symm

theorem payload_read (load : mem (.localSlot 14) = continued w.outputs)
    (ran : collect lib (phases worker payload) mem = some (xs,last)) :
    beforeExit worker payload last (.localSlot 55) = .bits 0 := by
  rw [← overwrite load] at ran
  have h := congrArg (fun z => z.map fun p => beforeExit worker payload p.2 (.localSlot 55)) ran
  exact (Option.some.inj h).symm

theorem matches_slot (load : mem (.localSlot d) = .bits n) (tag : tags d = n) :
    ∀ i m, some d = some i → mem (.localSlot i) = .bits m → tags i = m := by
  rintro i m eq got
  cases eq
  exact tag.trans (Datum.bits.inj (load.symm.trans got))
theorem located (hit : source worker bb.number = some bb) (live : bb.number ∈ route) :
    bb = firstBlock ∨
      bb = select ∨
      bb = hashes ∨
      bb = branch ∨
      bb = switch ∨
      bb = payload ∨
      bb = HayateRustUllbcGroupSelect.collect ∨
      bb = bound ∨
      bb = checkPath ∨
      bb = testPath ∨
      bb = finish ∨
      bb = done := by
  have h := List.mem_map_of_mem (f := source worker) live
  rw [hit] at h
  have eq : route.map (source worker) =
      [firstBlock,select,hashes,branch,switch,
      payload,HayateRustUllbcGroupSelect.collect,bound,checkPath,testPath,finish,done].map some := rfl
  rw [eq] at h
  simpa only [List.map_cons,List.map_nil,List.mem_cons,Option.some.injEq,
    List.not_mem_nil,or_false] using h
theorem agree (hit : source worker bb.number = some bb) (live : bb.number ∈ route)
    (seen : w.observed bb.number mem r)
    (ran : capture lib cleanup worker bb mem = some seg)
    (ready : Required bb.number reg tags) :
    Agrees worker (beforeExit worker bb seg.last) reg tags bb.exit := by
  obtain ⟨collected,go⟩ := captured ran
  rcases located hit live with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have e : firstBlock.exit = .check (.move (.slot 12 2098)) true
        (.bounds (.move (.slot 11 827)) (.copy (.slot 9 827))) 2 1 := rfl
    rw [e] at go
    exact matches_slot (read_slot (d := 12) rfl (asserted go).2) (tags := reg) ready
  · trivial
  · trivial
  · trivial
  · exact matches_slot (switch_read (w := w) seen collected) (tags := tags) ready
  · exact matches_slot (payload_read (w := w) seen collected) (tags := tags) ready
  · trivial
  · have e : bound.exit = .check (.move (.slot 42 2098)) true
        (.bounds (.move (.slot 43 827)) (.copy (.slot 41 827))) 19 15 := rfl
    rw [e] at go
    exact matches_slot (read_slot (d := 42) rfl (asserted go).2) (tags := reg) ready
  · trivial
  · have eq : mem = seg.last := (Prod.mk.inj (Option.some.inj collected)).2
    exact matches_slot (mem := seg.last) (d := 29) (n := 1) (by rw [← eq]; exact seen)
      (tags := tags) ready
  · trivial
  intro _ n value
  have got : (beforeExit worker done seg.last (.localSlot 0)).tag = some 0 :=
    return_tag (cleanup := cleanup) (pc := seg.next) (out := seg.out) go
  exact Eq.trans (show tags 0 = 0 from ready) (Option.some.inj (got.symm.trans value))
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcGroupTests
