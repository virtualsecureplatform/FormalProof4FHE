module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLoopKnown

@[expose] public section
/-! Derive all gate dimensions using only preflight entry data and the standard import contracts. -/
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

namespace Wiring
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcEffects (base)
variable {a₀ a₁ : Addr} {keep : List Nat} {m₀ m₁ m₂ : Heap}

open Scratch (Protected)
open Erasure (Base Annotation instrument)

theorem Scratch.Protected.instrumented {T : Type} {device : Imports (Base T)}
    (safe : Protected device) (note : Annotation α T) :
    Protected (instrument device note) := by
  intro i j x mem req ans y site ok
  obtain ⟨⟨r,t⟩,h,eq⟩ := Option.map_eq_some_iff.mp ok
  cases eq
  exact safe _ _ _ _ _ _ _ site h

def StartData (i : Nat) (a : Call α) (ps : List (Passage S)) :=
  (i = fused.id → Scratch.RotationEntry a ps) ∧
  (i = prefixed.id → PrefixEntry a ps) ∧
  (i = keyBatch.id → Scratch.SwitchEntry a ps)

theorem StartData.inputs (start : StartData i a ps) (path : Scratch.Path i ps) :
    Inputs i a ps := by
  by_cases rot : i = fused.id
  · subst i
    exact (start.1 rfl).inputs path
  by_cases pref : i = prefixed.id
  · subst i
    exact (start.2.1 rfl).inputs (path.trace (by decide))
  by_cases sw : i = keyBatch.id
  · subst i
    exact (start.2.2 rfl).inputs path
  intro pre p rest eq
  unfold fused.id prefixed.id keyBatch.id at *
  constructor
  · unfold fixedAt
    split <;> first | contradiction | exact True.intro
  intro r ev
  dsimp only [operandsAt]
  split <;> first | contradiction | exact True.intro

/-- Each visited role needs its original proof and setup values on
entering the relevant span. No per-gate input or output is supplied. -/
def Starts (lib : Imports S) (pick : Decode α S) (entry : Input α S) :=
  ∀ fuel depth i x mem xs post ans y a ps,
    VisitedFrame lib pick entry fuel depth i x mem xs post ans y a ps →
      StartData i a ps

theorem Starts.live (initial : Starts lib pick entry)
    (standard : StdLib.Realizes lib) (safe : Protected lib) : Live lib pick entry := by
  intro fuel depth i x mem xs post ans y a ps frame
  exact (initial _ _ _ _ _ _ _ _ _ _ _ frame).inputs
    ⟨lib,fuel,depth,post,y,_,x,standard,safe,frame.2.2.2⟩

theorem Starts.slots (initial : Starts lib pick entry)
    (standard : StdLib.Realizes lib) (safe : Protected lib) : Slots lib pick entry :=
  (initial.live standard safe).slots standard

theorem Starts.perGate {v : HayateLocations.Version}
    (initial : Starts lib pick entry) (standard : StdLib.Realizes lib) (safe : Protected lib)
    (ok : Checks lib pick entry m fx)
    (clean : DropSafe lib.cleanup)
    (primitive : m.primitive (library (rootId entry.api)).name entry.call)
    (pass : returned lib entry)
    (pub : Public m (entry.call.arg 0) (entry.call.arg 1)) (adapt : Adaptation m)
    (reg : Registered entry.api v k (entry.call.arg 2)) :
    Manifest.PerGate entry.api (entry.call.arg 3) k :=
  (initial.slots standard safe).perGate ok clean primitive pass pub adapt reg

end Wiring

end Loop
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
