module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceReceipts

@[expose] public section
/-! Reconstruct one complete block execution from the raw evaluator. The pre-call heap, operand receipt and post-call heap are unique for each starting state. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Call Model)
open HayateRustRun (Run Effects)
open HayateRustAccepted (Surface)
open HayateRustUllbc
open HayateRustUllbcProjection (Code Hook compile statements terminator)
open HayateRustUllbcValidation (blockOK table hookOK endOK)
open HayateRustMir (Block Register SiteRef)
open HayateRustOperands (Normal)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 42000
set_option exponentiation.threshold 1024

namespace MachineCode
variable {α S : Type} {i j : Nat} {raw : BasicBlock} {b : Block} {m : Model α} {fx : Effects α S}
    {a : Call α} {s : Surface} {x y : S}
open HayateRustUllbcHeap (Datum Heap Address Root operand read)
open HayateRustUllbcCall (Function Request Reply prepare resolve)
open HayateRustUllbcEffects (effects Change)
open HayateRustUllbcStore (write replace store root_eq)
open HayateRustUllbcMove (take takeAll)
open HayateRustUllbcEval (tagOrBits unsigned)
open HayateRustUllbcExit (Dispose)
variable {k d n u fuel depth : Nat} {inv : Invocation} {req : Request} {ref : SiteRef}
    {mem tail post after : Heap} {v val : Datum} {xs : List Datum} {ans : Reply}
    {cleanup : Dispose} {pc : Option Nat} {op : ResultOp}
open HayateRustUllbcBranchReads (present)
open HayateRustUllbcStore (rebuild away)
variable {slot : Root} {r : Register} {ptr : HayateRustUllbcHeap.Address} {src : Place} {arg : HayateRustUllbc.Operand}
    {args : List HayateRustUllbc.Operand} {tag : Nat} {rhs : HayateRustUllbc.Value} {st : HayateRustUllbc.Step} {ss : List HayateRustUllbc.Step}
open HayateRustUllbcRvalue (borrow aggregate)
open HayateRustUllbcHeap (address)
variable {x₀ x₁ : HayateRustUllbc.Operand} {expr : BinOp} {form : Aggregate} {cv : Cast}
open HayateRustMir (Statement Instruction Tick Steps Workers)
open HayateRustUllbcProjection (assignment lower)
variable {D : Type} {mark : D} {hook : Hook} {last : Bool} {stmt : Statement}
open HayateRustUllbcEffects (destination follow)
open HayateRustUllbcExit (leave readBits drop choose)
open HayateRustMir (Arm Method Terminator Exit markers)
open HayateRustJumps (Jump)
variable {code : Method} {term : Terminator} {exit : End} {cond : HayateRustUllbc.Operand}
    {ts us : List (Tick D)} {cs : List Change} {c : Change} {before : Heap}
open HayateRustUllbcResult (Payload transform)
open HayateRustMir (Callee Poll)
open HayateRustUllbcProjection (regular callee)
variable {f : Payload} {id : Nat} {input : Datum} {rest : List Datum}
variable {lib : Imports S} {h : Handler S} {child : Child S} {current updated resultHeap : Heap}
    {z : S} {meth : Callee}

theorem Observed.executed {event : Option Receipt}
    (ev : Observed h i j x mem exit after y event) :
    call h i j x mem exit = some (after,y) := by
  cases ev with
  | localOnly _ ok => cases exit <;> first | rfl | contradiction
  | invoked receipt _ _ seen =>
    simp only [call,invoke,seen.prepared,Option.bind_eq_bind,Option.bind_some,
      seen.called,seen.present,seen.changed,seen.placed]
    rfl

/-- A division of one evaluated block at its source call. All the heaps
and the receipt are determined by the starting block and machine state. -/
structure Passage (S : Type) where
  number : Nat
  mem : Heap
  start : S
  raw : BasicBlock
  code : Block
  middle : Heap
  event : Option Receipt
  current : Heap
  next : Option Nat
  after : Heap
  stop : S

namespace Passage
variable (p : Passage S)

structure Valid (h : Handler S) (cleanup : Dispose) (i : Nat) : Prop where
  hit : source i p.number = some p.raw
  project : control i p.number = some p.code
  aligned : Aligned i p.raw p.code
  localRun : localSteps p.raw.body p.mem = some p.middle
  called : Observed h i p.number p.start p.middle p.raw.exit p.current p.stop p.event
  leaves : leave cleanup false p.current p.raw.exit = some (p.next,p.after)

variable {p} {p' : Passage S}

theorem recover (hit : source i j = some raw)
    (ok : block h cleanup i raw mem x = some (pc,after,y)) :
    ∃ p : Passage S, p.Valid h cleanup i ∧
      p.number = j ∧ p.mem = mem ∧ p.start = x ∧
      p.next = pc ∧ p.after = after ∧ p.stop = y := by
  obtain ⟨b,pick,align⟩ := selected hit
  obtain ⟨middle,current,localRun,call,exit⟩ := block_parts ok
  rw [MachineCode.number hit] at call
  obtain ⟨event,link⟩ := observed call
  exact ⟨⟨j,mem,x,raw,b,middle,event,current,pc,after,y⟩,
    ⟨hit,pick,align,localRun,link,exit⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem Valid.executed (passage : p.Valid h cleanup i) :
    block h cleanup i p.raw p.mem p.start = some (p.next,p.after,p.stop) := by
  simp only [block,passage.localRun,Option.bind_eq_bind,Option.bind_some,
    MachineCode.number passage.hit,passage.called.executed,passage.leaves]
  rfl

theorem Valid.unique (one : p.Valid h cleanup i) (two : p'.Valid h cleanup i)
    (position : p.number = p'.number) (heap : p.mem = p'.mem)
    (start : p.start = p'.start) : p = p' := by
  have sameRaw := Option.some.inj
    (one.hit.symm.trans ((congrArg (source i) position).trans two.hit))
  have sameCode := Option.some.inj
    (one.project.symm.trans ((congrArg (control i) position).trans two.project))
  have middle := one.localRun
  rw [sameRaw,heap,two.localRun] at middle
  have final := one.executed
  rw [sameRaw,heap,start,two.executed] at final
  have observed := one.called
  rw [position,start,←Option.some.inj middle,sameRaw] at observed
  obtain ⟨next,others⟩ := Prod.mk.inj (Option.some.inj final)
  obtain ⟨after,stop⟩ := Prod.mk.inj others
  rw [←stop] at observed
  have current := (Prod.mk.inj
    (Option.some.inj (two.called.executed.symm.trans observed.executed))).1
  rw [←current] at observed
  have event := observed.unique two.called
  have mid := Option.some.inj middle
  cases p
  cases p'
  simp only at *
  subst_vars
  rfl

end Passage

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
