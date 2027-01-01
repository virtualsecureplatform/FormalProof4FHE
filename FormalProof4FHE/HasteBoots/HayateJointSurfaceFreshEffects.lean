module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshReplies

@[expose] public section
/-! Recover all foreign effects and rule out virtual invocations of translated helpers. -/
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

open Loop Loop.Wiring Loop.Wiring.Prelude
open Erasure (Base Annotation instrument Note)
open Logged (Router Script)
open HayateRustCalls (Value)
open HayateDesign (Setup)
open InputIndexedOracle (World)
variable {T : Type} {obj : Setup → Bool → Value α} {setup : Setup} {w : World}
    {device : Imports (Base T)} {table : Router α T} {start stop : Base T}
    {radix : Radix} {other : Other} {actions : Parents.ParentMethods T}
    {mode : Logged.Method α T} {tagged : Note α}
open Cells (Services Choice)
open Erasure (State project)
open HayateFlow (Cursor)
open HayateRustTokens (Token)
open Wire (Bytes)
variable {svc : Services α T} {name : String}
    {s₀ s₁ : State α T} {c : Call α}
variable {point : Decode α (State α T)} {step₀ : Passage (State α T)}
    {tokens : List Token} {chunks : List Bytes} {c' : Call α}

def monitored (table : Router α T) (obj : Setup → Bool → Value α) (setup : Setup)
    (w : World) (device : Imports (Base T)) :=
  instrument device (table.note obj setup w)

theorem leaf (ok : table.Handles obj setup w device)
    (routing : ∀ i j x mem req, Routed i j (table.select i j x mem req))
    (top : i < count)
    (valid : step₀.Valid (handler (monitored table obj setup w device) fuel depth)
      device.cleanup i)
    (hit : Tick.call ref flag data ∈ step₀.notes i mark)
    (dest : (site i ref).target = .foreign name) :
    (Logged.effects obj setup w (emittedBy table w)).leaf name
      (decode table point i a step₀) step₀.start step₀.stop := by
  have check := kind top valid hit dest
  have owner := marked valid top hit
  cases real : reference (siteHooks i step₀.number) with
  | none =>
    have same := no_io valid top owner real
    simp only [correctKind,real,Option.isSome_none,Bool.false_eq_true,ite_false,
      Bool.and_eq_true,bne_iff_ne] at check
    rw [same]
    exact silent_marker check.1
  | some other =>
    obtain rfl := active owner real
    obtain ⟨ev,event,run⟩ :=
      invoked (lib := monitored table obj setup w device) top valid hit real dest
    rw [decode,event]
    exact imported ok real dest check (routing ..) run

theorem external_call (top : i < count) (valid : p.Valid h cleanup i)
    (hit : Tick.call ref flag data ∈ p.notes i mark)
    (dest : (site i ref).target = .foreign name) (named : name ∈ primitiveNames) :
    reference (siteHooks i p.number) = some ref := by
  have check := kind top valid hit dest
  cases real : reference (siteHooks i p.number) with
  | none =>
    simp [correctKind,real,named] at check
  | some other => exact congrArg some (active (marked valid top hit) real)

end Fresh
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
