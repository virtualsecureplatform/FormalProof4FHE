module
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePerGate

@[expose] public section
/-! Track the concrete successful private frames through the nested verifier semantics. -/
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

/-- Every monomorphized body has a distinct full name in the projected
graph. A region can therefore recover its index from the function. -/
def names := (List.range count).map fun j => (library j).name

theorem distinct : names.Nodup := by decide +kernel

theorem index (left : i < count) (right : j < count)
    (same : (library i).name = (library j).name) : i = j := by
  have hi : i < names.length := by simpa [names] using left
  have hj : j < names.length := by simpa [names] using right
  apply (distinct.getElem_inj_iff (hi := hi) (hj := hj)).mp
  simpa only [names,List.getElem_map,List.getElem_range] using same

/-- Retain the executed blocks, first memory, final reply and exactly
the event sequence consumed by the private body. -/
def Origin (lib : Imports S) (pick : Decode α S) (entry : Input α S)
    (i : Nat) (a : Call α) (x y : S) (log : List (Line α S)) :=
  ∃ fuel depth mem xs post ans ps,
    VisitedFrame lib pick entry fuel depth i x mem xs post ans y a ps ∧
    log = events (journal i (markAt pick i a) ps)

def tracked (lib : Imports S) (pick : Decode α S) (entry : Input α S) (fx : Effects α S) :
    Effects α S where
  leaf := fx.leaf
  region body a x y lines := ∀ i, i < count → (library i).name = body.name →
    i ≠ rootId entry.api → Origin lib pick entry i a x y lines

theorem Checks.tracked (ok : Checks lib pick entry m fx) (clean : DropSafe lib.cleanup) :
    Correspondence (visible lib pick entry) lib m (Blocks.tracked lib pick entry fx) := by
  refine ⟨clean,?_,?_⟩
  · intro fuel depth i x mem xs post ans y a ps frame ret reach trace pre p rest eq
    have seen : p ∈ ps := by rw [eq];exact List.mem_append_right _ List.mem_cons_self
    have op := ok.slots _ _ _ _ _ _ _ _ _ _ _ ⟨reach,frame,ret,trace⟩ pre p rest eq
    exact Operands.visited reach frame ret trace seen
      ⟨op.changes,op.branches,op.args,op.primitive⟩
  intro fuel depth i x mem xs post ans y a ps frame ret reach trace
  have step : VisitedFrame lib pick entry fuel depth i x mem xs post ans y a ps :=
    ⟨reach,frame,ret,trace⟩
  refine ⟨ok.result _ _ _ _ _ _ _ _ _ _ _ step,?_⟩
  intro j top same _
  cases index top frame.top same
  exact ⟨_,_,_,_,_,_,_,step,rfl⟩

theorem Checks.recorded (ok : Checks lib pick entry m fx) (clean : DropSafe lib.cleanup)
    (primitive : m.primitive (library (rootId entry.api)).name entry.call)
    (pass : returned lib entry) :
    Run library m (Blocks.tracked lib pick entry fx) (.body (rootId entry.api))
      entry.call entry.start entry.stop := by
  obtain ⟨fuel,depth,raw⟩ := pass
  refine Port.forward (ok.tracked clean) raw Reach.first primitive ?_
  intro j top eq different
  have within : rootId entry.api < count := by cases entry.api <;> decide
  exact False.elim (different (index top within eq))

theorem origin (run : Run library m (tracked lib pick entry fx) (.body i) a x y)
    (top : i < count) (other : i ≠ rootId entry.api) :
    ∃ log, Origin lib pick entry i a x y log := by
  cases run with
  | frame _ lines _ region _ _ _ _ => exact ⟨lines,region i top rfl other⟩

end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
