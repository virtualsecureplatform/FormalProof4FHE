module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLoopSlices

@[expose] public section
/-! Recover all indexed source comparisons from read-only slots on actual successful frames. -/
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
namespace Loop
variable {target src dst : Nat}
variable {dgm : Diagram} {reqs : Demand}
open HayateRustMir (Destinations)

/-- Local reads for the three validation bodies. The item number is a
function of the prefix of the returned execution. -/
def measures (i : Nat) (a : Call α) (pre : List (Passage S)) (p : Passage S) :=
  (i = fused.id → mainInputs a (indexAt rotation pre) p.number p.mem) ∧
  (i = prefixed.id → prefixInputs a (indexAt prefixScan pre) p.number p.mem) ∧
  (i = keyBatch.id → keyInputs a (indexAt switching pre) p.number p.mem)

def Slots (lib : Imports S) (pick : Decode α S) (entry : Input α S) :=
  ∀ fuel depth i x mem xs post ans y a ps,
    VisitedFrame lib pick entry fuel depth i x mem xs post ans y a ps →
    ∀ pre p rest, ps = pre ++ p :: rest → measures i a pre p

theorem Slots.rows (info : Slots lib pick entry) (ord : Ordered lib pick entry i a x y) :
    Rows i a := by
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    refine main ord ?_
    intro fuel depth mem xs post ans ps visit pre p rest eq
    exact (info _ _ _ _ _ _ _ _ _ _ _ visit pre p rest eq).1 rfl
  · rintro rfl
    refine scanned_rows ord ?_
    intro fuel depth mem xs post ans ps visit pre p rest eq
    exact (info _ _ _ _ _ _ _ _ _ _ _ visit pre p rest eq).2.1 rfl
  rintro rfl
  refine key ord ?_
  intro fuel depth mem xs post ans ps visit pre p rest eq
  exact (info _ _ _ _ _ _ _ _ _ _ _ visit pre p rest eq).2.2 rfl

theorem Slots.perGate {v : HayateLocations.Version}
    (info : Slots lib pick entry) (ok : Checks lib pick entry m fx)
    (clean : DropSafe lib.cleanup)
    (primitive : m.primitive (library (rootId entry.api)).name entry.call)
    (pass : returned lib entry)
    (pub : Public m (entry.call.arg 0) (entry.call.arg 1)) (adapt : Adaptation m)
    (reg : Registered entry.api v k (entry.call.arg 2)) :
    Manifest.PerGate entry.api (entry.call.arg 3) k :=
  ok.inside clean primitive pass pub adapt reg (fun _ _ _ _ h => info.rows h)

end Loop
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
