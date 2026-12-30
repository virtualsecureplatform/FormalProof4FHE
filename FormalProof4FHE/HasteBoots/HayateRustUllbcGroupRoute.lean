module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcGroupVote

@[expose] public section
/-!
# Preserve the two private receipts and branch operands on the successful group route
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcGroupRoute

open HayateRustSource
open HayateRustUllbc (BasicBlock Invocation End Step Operand Place)
open HayateRustUllbcHeap (Datum Heap Root Address)
open HayateRustUllbcRvalue (step assign evaluate)
open HayateRustUllbcSlotEffects (intact arguments moved body exit)
open HayateRustUllbcReadOnlyCalls (Quiet keeps)
open HayateRustUllbcGuards (separate avoids follow need)
open HayateRustUllbcSeparate (writing taking)
open HayateRustUllbcLength (targets destination)
open HayateRustUllbcConditions (source source_mem source_number)
open HayateRustUllbcGuardTail (SafeDrop dropped later)
open HayateRustUllbcHashState (Output digest Read service Bytes)
open HayateRustUllbcCall (Reply Request prepare prepared)
open HayateRustUllbcExit (Dispose leave)
open HayateRustUllbcDriver (Handler Receipt call invoke block run Next)
open HayateRustUllbcStack (Frame Imports Child handler children)
open HayateRustUllbcWorkerLibrary (libraryFor)
open HayateRustUllbcLocalLibrary (Local)
open HayateRustUllbcParallel (Order)
open HayateRustUllbcTableServices (Eval helpers)
open HayateRustUllbcReplay (Good completed)
open HayateRustUllbcResultCall (assigned)
open HayateRustUllbcStackReturn (at_site Returned)
open HayateRustUllbcGuardMoves (original transferred)
open HayateRustUllbcBranchReads (present)
open HayateRustUllbcMove (take takeAll)
open HayateRustUllbcDigestReturns (Produced library)
open HayateRustUllbcStore (replace root_eq write)
open HayateRustUllbcVectorSites (raw)
open HayateRustUllbcCallSites (primary)
open HayateRustReturnValues (target)
open HayateRustUllbcGroupSlice (firstBlock flag flag_lt)
open HayateRustUllbcRelocate (value push address map_eq)
open HayateRustUllbcMirror (enter mirror Mirror)
open HayateRustUllbcLeafSlots (result vector each)
open HayateRustUllbcBranchReads (read_slot)
open HayateRustUllbcExit (asserted)
open HayateRustUllbcRvalue (borrow)
open HayateRustUllbcCallbackChild (forwarded)
open HayateRustUllbcCallbackFrame (twice)
open HayateRustUllbcGroupLayout
open HayateRustUllbcCallbackFrame (overwrite)
open HayateRustUllbcGroupFields
open HayateRustUllbcTableBorrows (reborrow)
open HayateRustUllbcGroupFirst (measured)
open HayateRustUllbcGroupSelect
open HayateRustUllbcGroupMembers (borrowed withMembers)
open HayateRustUllbcGroupMembers (asking)
open HayateRustUllbcGroupLeafArgs
open HayateRustUllbcExit (success)
open HayateRustUllbcLeafSlots (handlerFor)
open HayateRustUllbcGroupHashed
open HayateRustUllbcGroupUnwrap (continued branched switched extracted)
open HayateRustUllbcGroupLayout.Layout (digests)
open HayateRustUllbcGroupDigests (sliced sliced_image collected)
open HayateRustUllbcGroupPathBound (validated image checked)
open HayateRustUllbcGroupPathArgs
open HayateRustUllbcPathResult (unchanged)
open HayateRustUllbcExit (drop)
open HayateRustUllbcGroupVote (checked_path accepted_path dropping stopped)
open HayateRustUllbcGroupPathBound (in_range)
open HayateRustUllbcGuardRun (continuation)
open HayateRustUllbcWorkerInputs (producing)
open HayateRustUllbcWorkerLibrary (scheduled)
open HayateRustUllbcLocalLibrary (restrict)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {i j k n d u fuel depth gas : Nat} {bb : BasicBlock} {inv : Invocation}
    {s t : S} {mem post after out : Heap} {r : Next S} {pc : Option Nat}
    {a : Reply} {ev : Option Receipt} {xs : List Datum}
    {lib : Imports S} {cleanup : Dispose} {h env : Handler S} {p : Local}
    {orders : Order S} {child : Child S} {read : Read} {e : End} {v : Datum} {z : Output}
variable {eval : Eval} {req : Request} {cur : Heap}
variable {ds : List Output} {msg : Bytes}
variable {addr : Address} {cap len : Nat}
variable {base prior : Heap} {index : Nat}
variable {l : Layout} {changes : List (Nat × Datum)}
    {ty src dst dest arg f q field inner : Nat} {mode : Bool}
variable {members : List Datum} {ans : Reply} {final changed : Heap}
structure Witness where
  base : Heap
  layout : Layout
  index : Nat
  members : List Datum
  outputs : List Output

def route : List Nat := [0,2,4,6,8,9,12,16,19,21,22,24]

def next : Nat → Option Nat
  | 0 => some 2
  | 2 => some 4
  | 4 => some 6
  | 6 => some 8
  | 8 => some 9
  | 9 => some 12
  | 12 => some 16
  | 16 => some 19
  | 19 => some 21
  | 21 => some 22
  | 22 => some 24
  | _ => none

namespace Witness

variable (u : Witness)

def Fits (read : Read) : Prop :=
  u.layout.Loaded u.base ∧
  (u.layout.members u.index).load u.base = some (.vector u.members) ∧
  u.members.length < 2^64 ∧ u.index % 2^64 < u.layout.ng % 2^64 ∧
  u.index % 2^64 < u.layout.np % 2^64 ∧
  u.outputs.length = u.layout.nq % 2^64 ∧ each read u.outputs

def HashReceipt (ev : Option Receipt) :=
  ∃ after, Mirror u.base after ∧ ev = some
    ⟨after,request u.layout u.index u.members.length,⟨result u.outputs,[]⟩⟩

def PathReceipt (ev : Option Receipt) :=
  ∃ after, Mirror u.base after ∧
    (Address.slice digests u.outputs.length).load after =
      some (.array (u.outputs.map digest)) ∧
    ev = some ⟨after,pathRequest u.layout u.index u.outputs,⟨.bits 1,[]⟩⟩

def observed (j : Nat) (mem : Heap) (r : Next S) : Prop :=
  match j with
  | 0 => r.heap (.localSlot 11) = .bits u.layout.ng
  | 4 => u.HashReceipt r.receipt
  | 8 | 9 => mem (.localSlot 14) = continued u.outputs
  | 16 => r.heap (.localSlot 41) = .bits u.layout.np
  | 19 => u.PathReceipt r.receipt
  | 21 => mem (.localSlot 29) = .bits 1
  | _ => True

end Witness

variable {w : Witness}

/-- The block transition is part of this certificate, so a later
    projection can recover its observations by determinism. -/
inductive Follows (h : Handler S) (cleanup : Dispose) (w : Witness) :
    Option Nat → Heap → S → Prop
  | stop {mem : Heap} {s : S} : Follows h cleanup w none mem s
  | cons {j : Nat} {bb : BasicBlock} {mem : Heap} {s : S} {r : Next S} (atSource : source worker j = some bb)
      (live : bb.number ∈ route)
      (ran : block h cleanup worker bb mem s = some r)
      (go : r.pc = next bb.number) (seen : w.observed bb.number mem r)
      (tail : Follows h cleanup w r.pc r.heap r.state) :
      Follows h cleanup w (some j) mem s

theorem follow (pre : Follows h cleanup w (some bb.number) mem s)
    (hit : source worker bb.number = some bb)
    (ran : block h cleanup worker bb mem s = some r) :
    bb.number ∈ route ∧ r.pc = next bb.number ∧ w.observed bb.number mem r ∧
      Follows h cleanup w r.pc r.heap r.state := by
  cases pre with
  | cons lookup live move go seen tail =>
    cases Option.some.inj (hit.symm.trans lookup)
    cases Option.some.inj (ran.symm.trans move)
    exact ⟨live,go,seen,tail⟩
theorem proceed (hit : source worker j = some bb)
    (ran : run h cleanup worker gas (some j) mem s = some (post,t)) :
    ∃ n r, block h cleanup worker bb mem s = some r ∧
      run h cleanup worker n r.pc r.heap r.state = some (post,t) := by
  cases gas with
  | zero => contradiction
  | succ n =>
    obtain ⟨_,r,pos,step,tail⟩ := HayateRustUllbcDriver.split ran
    cases hit.symm.trans pos
    exact ⟨n,r,step,tail⟩

theorem combine (hit : source worker j = some bb)
    (live : bb.number ∈ route) (ran : block h cleanup worker bb mem s = some r)
    (go : r.pc = next bb.number) (seen : w.observed bb.number mem r)
    (tail : Follows h cleanup w (next bb.number) r.heap r.state) :
    Follows h cleanup w (some j) mem s :=
  .cons hit live ran go seen (by rw [go]; exact tail)

/-- Both private method executions used the same receiver state and
    the same nesting budget. The borrowed vector is still in scope
    in the heap after the Merkle arguments have been moved. -/
structure Frames (lib : Imports S) (cleanup : Dispose) (fuel depth : Nat)
    (s : S) (w : Witness) : Prop where
  hashes : ∃ n post after, depth = n+1 ∧ Mirror w.base after ∧
    Frame lib cleanup fuel n tableLeaves.id s after
      (w.layout.shift.leaves w.index w.members.length) post ⟨result w.outputs,[]⟩ s
  path : ∃ n post after, depth = n+1 ∧ Mirror w.base after ∧
    (Address.slice digests w.outputs.length).load after = some (.array (w.outputs.map digest)) ∧
    Frame lib cleanup fuel n multiPath.id s after
      (w.layout.shift.merkle w.index w.outputs.length) post ⟨.bits 1,[]⟩ s

theorem same (hit : source worker j = some bb)
    (ran : Run eval p orders read env cleanup fuel depth bb mem s = some r) : r.state = s :=
  HayateRustUllbcDigestReceiver.step_state
    (HayateRustUllbcDigestReceiver.nested (helpers eval p) orders (service read)
      env cleanup fuel depth)
    (by decide +kernel) (source_mem hit) ran

abbrev Exec (eval : Eval) (p : Local) (orders : Order S) (read : Read) (env : Handler S)
    (cleanup : Dispose) (fuel depth : Nat) :=
  run (handlerFor eval p orders read env cleanup fuel depth) cleanup worker

theorem later_step (safe : SafeDrop cleanup)
    (ran : Exec eval p orders read env cleanup fuel depth gas pc mem s = some (post,t))
    (good : Good worker none post) : later worker pc mem :=
  continuation (fuel := fuel) (depth := depth) (f := (helpers eval p).payload)
    (lib := restrict (producing (helpers eval p))
      (scheduled orders (HayateRustUllbcDigestSites.separate (service read) env)))
    safe top ran good
theorem step_at (hit : source worker j = some bb)
    (ran : Exec eval p orders read env cleanup fuel depth gas (some j) mem s = some (post,t)) :
    ∃ n r, Run eval p orders read env cleanup fuel depth bb mem s = some r ∧
      r.state = s ∧ Exec eval p orders read env cleanup fuel depth n r.pc r.heap s =
        some (post,t) := by
  obtain ⟨n,r,move,tail⟩ := proceed hit ran
  have state := same (read := read) (eval := eval) hit move
  rw [state] at tail
  exact ⟨n,r,move,state,tail⟩

theorem link (hit : source worker j = some bb)
    (live : bb.number ∈ route)
    (ran : Run eval p orders read env cleanup fuel depth bb mem s = some r)
    (go : r.pc = next bb.number) (seen : w.observed bb.number mem r)
    (tail : Follows (handlerFor eval p orders read env cleanup fuel depth) cleanup w
      (next bb.number) r.heap s) :
    Follows (handlerFor eval p orders read env cleanup fuel depth) cleanup w (some j) mem s := by
  exact combine hit live ran go seen (by rw [same hit ran]; exact tail)
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcGroupRoute
