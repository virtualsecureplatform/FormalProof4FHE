module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshKinds

@[expose] public section
/-! A nonvirtual foreign marker witnesses the exact method invocation after Rust operand evaluation. -/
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
variable {p p' : Passage S} {ps qs : List (Passage S)} {event : Option Receipt}
    {receipt : Receipt} {gas : Nat}
variable {flag : Bool} {data : D}
open HayateRustOperands (Journal Execute Executes Invoke)
open HayateRustRun (Line)
open HayateRustMir (events)
variable {reg reg' reg'' : Journal α} {instr instr' : List (Tick (HayateRustRun.Span α S))}
    {invoke₁ invoke₂ : Invoke α S} {base : S} {log : List (Line α S)}
    {action : Call α}
variable {view : View α S}
open HayateRustCalls (Guard)
namespace Blocks
open HayateRustOperands (Dispatch Ready evaluate)
variable {pick : Decode α S} {entry : Input α S}
namespace Fresh
variable {dst idx : Nat} {span : HayateRustRun.Span α S}
    {pre restSteps : List (Passage S)}

variable {name : String}

theorem has_receipt (valid : p.Valid h cleanup i)
    (hit : Tick.call ref flag data ∈ p.notes i mark)
    (real : reference (siteHooks i p.number) = some ref) :
    ∃ ev, p.event = some ev := by
  cases yes : p.event with
  | some ev => exact ⟨ev,rfl⟩
  | none =>
    rw [Passage.notes,List.mem_append,List.mem_append] at hit
    rcases hit with (cmp | op) | final
    · rw [local_site cmp] at real
      contradiction
    · have termEq := valid.aligned.exit
      rw [MachineCode.number valid.hit] at termEq
      rw [Passage.operation,yes,←termEq] at op
      rw [ret_hook op] at real
      contradiction
    rw [Passage.controls,leaveReports,List.mem_append] at final
    rcases final with test | trailer
    · obtain ⟨_,_,bad⟩ := List.mem_map.mp test
      contradiction
    rw [last_site valid trailer] at real
    contradiction

theorem invoked (top : i < count) (valid : p.Valid (handler lib fuel depth) lib.cleanup i)
    (hit : Tick.call ref flag data ∈ p.notes i mark)
    (real : reference (siteHooks i p.number) = some ref) (dest : (site i ref).target = .foreign name) :
    ∃ ev, p.event = some ev ∧
      lib.foreign i p.number p.start ev.taken ev.request = some (ev.answer,p.stop) := by
  obtain ⟨ev,yes⟩ := has_receipt valid hit real
  refine ⟨ev,yes,?_⟩
  have seen := valid.called
  rw [yes] at seen
  obtain ⟨⟨_,_,term⟩,exec⟩ := seen.visible
  have target := (resolve_call (coherent top valid.hit term) exec.prepared).1
  rw [real,Option.bind_some,dest] at target
  have entered := exec.called
  have external : Results.lookup ev.inv.func = none := by
    cases atOp : Results.lookup ev.inv.func with
    | none => rfl
    | some pair =>
      rcases pair with ⟨id,op⟩
      have bad := (Results.recognized (Results.consistent top valid.hit term) atOp).2.2.1
      rw [real] at bad
      contradiction
  rw [handler,dispatch,target,(HayateRustUllbcCall.prepared exec.prepared).1,external] at entered
  exact entered

end Fresh
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
