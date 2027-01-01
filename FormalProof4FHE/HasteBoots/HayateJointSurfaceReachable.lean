module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceReach

@[expose] public section
/-! Limit the data checks to the public result and its successful callees. Derive the graph and all wrapper transitions. -/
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
variable {pick : Decode α S} {input : Input α S}

def VisitedFrame (lib : Imports S) (pick : Decode α S) (input : Input α S)
    (fuel depth i : Nat) (x : S) (mem : Heap) (xs : List Datum) (post : Heap)
    (ans : Reply) (y : S) (a : Call α) (ps : List (Passage S)) :=
  Reach lib pick input i x mem xs ans y a ∧ Frame lib fuel depth i x mem xs post ans y ∧
    passed i post ∧ Execution (handler lib fuel depth) lib.cleanup i post y
      (some 0) (enter i mem xs) x ps

/-- These two data checks can be established on the visited slots of
the Rust frames. The block order, graph path and recursive execution
are consequences of evaluator success. -/
structure Checks (lib : Imports S) (pick : Decode α S) (input : Input α S) (m : Model α)
    (fx : Effects α S) : Prop where
  slots : ∀ fuel depth i x mem xs post ans y a ps,
    VisitedFrame lib pick input fuel depth i x mem xs post ans y a ps →
    ∀ pre p rest, ps = pre ++ p :: rest →
      Operands pick lib m fx fuel depth i a p
        (scan (methods i) (fun _ => none) (journal i (markAt pick i a) pre))
  result : ∀ fuel depth i x mem xs post ans y a ps,
    VisitedFrame lib pick input fuel depth i x mem xs post ans y a ps →
    m.primitive (library i).name a

theorem Checks.correspondence (ok : Checks lib pick input m fx) (clean : DropSafe lib.cleanup)
    (regions : ∀ body c x y log, fx.region body c x y log) :
    Correspondence (visible lib pick input) lib m fx := by
  refine ⟨clean,?_,?_⟩
  · intro fuel depth i x mem xs post ans y a ps frame ret reach trace pre p rest eq
    have seen : p ∈ ps := by rw [eq];exact List.mem_append_right _ List.mem_cons_self
    exact Operands.visited reach frame ret trace seen
      (ok.slots _ _ _ _ _ _ _ _ _ _ _ ⟨reach,frame,ret,trace⟩ pre p rest eq)
  intro fuel depth i x mem xs post ans y a ps frame ret reach trace
  exact ⟨ok.result _ _ _ _ _ _ _ _ _ _ _ ⟨reach,frame,ret,trace⟩,regions ..⟩

def returned (lib : Imports S) (input : Input α S) :=
  ∃ fuel depth, children lib fuel depth (rootId input.api) input.start input.heap
    (Port.arguments input.api input.gates) = some (Port.success,input.stop)

theorem Checks.run (ok : Checks lib pick input m fx) (clean : DropSafe lib.cleanup)
    (regions : ∀ body c x y log, fx.region body c x y log)
    (primitive : m.primitive (library (rootId input.api)).name input.call)
    (pass : returned lib input) :
    Run library m fx (.body (rootId input.api)) input.call input.start input.stop := by
  obtain ⟨fuel,depth,raw⟩ := pass
  exact Port.forward (ok.correspondence clean regions) raw Reach.first primitive (regions ..)

end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
