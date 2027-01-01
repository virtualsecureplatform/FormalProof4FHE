module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceReturnWrites

@[expose] public section
/-! Reduce the block step to the actual loans, guard operands, successful calls and unmarked imports. -/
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
variable {gs : List Guard} {span : HayateRustRun.Span α S}
open HayateRustUllbcEffects (Path)
open HayateRustUllbcRelocate (push)
open HayateRustUllbcWriteback (Updates)
variable {loans : List Path}

theorem absent (hit : p.event = some receipt) (top : i < count)
    (valid : p.Valid h cleanup i)
    (unmarked : events (p.notes i mark) = []) :
    reference (siteHooks i p.number) = none := by
  have called := valid.called
  rw [hit] at called
  obtain ⟨⟨_,_,invoked⟩,_⟩ := called.visible
  rw [← report_reference (coherent top valid.hit invoked) receipt.answer.value]
  cases tag : record receipt.answer.value (mode i p.number receipt.inv) with
  | none => rfl
  | some pair =>
    rcases pair with ⟨ref,flag⟩
    simp only [Passage.notes,Passage.operation,hit,emitted,callReports,tag,events,
      List.flatMap_append,List.flatMap_cons,Tick.events,List.flatMap_nil,
      List.append_eq_nil_iff,List.cons_ne_nil,and_false,false_and] at unmarked

theorem Changes.idle (laws : Changes lib fuel depth i p) (top : i < count)
    (valid : p.Valid (handler lib fuel depth) lib.cleanup i)
    (unmarked : events (p.notes i mark) = []) : p.stop = p.start := by
  have called := valid.called
  cases ev : p.event with
  | none =>
    rw [ev] at called
    exact called.absent.2.2
  | some r =>
    rw [ev] at called
    obtain ⟨⟨_,_,invoked⟩,seen⟩ := called.visible
    have no := absent ev top valid unmarked
    have prim := (resolve_call (coherent top valid.hit invoked) seen.prepared).1
    rw [no,Option.bind_none] at prim
    have actual := seen.called
    rw [handler,dispatch,prim] at actual
    simp only at actual
    split at actual
    · obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp actual
      exact (Prod.mk.inj eq).2.symm
    rename_i flag
    exact (laws.foreign _ ev prim flag actual).2 no

/-- Checks on one visited block. Neither the updated table of return
values nor a proof of a child run is supplied by the representation. -/
structure Visited (view : View α S) (lib : Imports S) (m : Model α) (fx : Effects α S)
    (fuel depth i : Nat) (a : Call α) (p : Passage S) (reg : Journal α) : Prop where
  changes : Changes lib fuel depth i p
  branches : guards (methods i) m a reg (p.notes i (view.point i a p))
  operands : calls (methods i) m a (view.requests m fx p) reg
    (view.point i a p) (p.notes i (view.point i a p))

theorem Visited.checked (ok : Visited view lib m fx fuel depth i a p reg) (top : i < count)
    (valid : p.Valid (handler lib fuel depth) lib.cleanup i) :
    let instr := p.notes i (view.point i a p)
    safeReceipt p.event ∧ Execute (methods i) m a (view.requests m fx p) reg p.start instr
      p.stop (scan (methods i) reg instr) :=
  ⟨ok.changes.safe valid,(valid.sparse top _).execute ok.branches ok.operands
    (ok.changes.idle top valid)⟩

end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
