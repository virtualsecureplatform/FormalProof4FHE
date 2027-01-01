module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLoopGateLengths

@[expose] public section
/-! Match all five radix requests to their actual configuration records. -/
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

namespace Prelude
variable {Q : Cell} {left : Bool} {root cfg : Addr}
open HayateRustVerifiers (role gates packet)
open Scratch (RotationData SwitchData Protected)
open HayateRustCalls (Value)

open Scratch (unchanged)
variable {back : Incoming} {pcs rest pre : List Nat} {origin : Heap}
variable {radix : Radix} {other : Other} {fn : Nat}

theorem Transition.rotDecomposition (step : Transition lib fused.id 50 mem after)
    (std : Methods lib radix other) (outer : Outer cfg)
    (arg : mem (.localSlot 57) = .pointer cfg none)
    (load : cfg.load mem = some mainConfig) :
    ∃ n u, after (.localSlot 62) = okValue 124 (decomp n u) := by
  have wire : Wired fused.id 50 mem [.pointer cfg none] [] := by
    rw [←overwrite arg]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  exact radix.config _ (step.receiver (fn := 78) std rfl rfl (by decide) wire
    ((wire.saved.load outer).trans load))

theorem Transition.rotDigits (step : Transition lib fused.id 56 mem after)
    (std : Methods lib radix other) (arg : mem (.localSlot 60) = decomp n u) :
    after (.localSlot 71) = okValue 127 (.bits 8) := by
  have wire : Wired fused.id 56 mem [.pointer (.root (.localSlot 60)) none] [60] :=
    ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  refine radix.digits n u _ (step.receiver (fn := 80) std rfl rfl (by decide) wire ?_)
  rw [Addr.load,wire.saved.slot_eq (List.mem_singleton_self _),arg]
  rfl

theorem Transition.preDecomposition (step : Transition lib prefixed.id 34 mem after)
    (std : Methods lib radix other) (outer : Outer cfg)
    (arg : mem (.localSlot 37) = .pointer cfg none)
    (load : cfg.load mem = some mainConfig) :
    ∃ n u, after (.localSlot 42) = okValue 124 (decomp n u) := by
  have wire : Wired prefixed.id 34 mem [.pointer cfg none] [] := by
    rw [←overwrite arg]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  exact radix.config _ (step.receiver (fn := 78) std rfl rfl (by decide) wire
    ((wire.saved.load outer).trans load))

theorem Transition.preDigits (step : Transition lib prefixed.id 40 mem after)
    (std : Methods lib radix other) (arg : mem (.localSlot 40) = decomp n u) :
    after (.localSlot 51) = okValue 127 (.bits 8) := by
  have wire : Wired prefixed.id 40 mem [.pointer (.root (.localSlot 40)) none] [40] :=
    ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  refine radix.digits n u _ (step.receiver (fn := 80) std rfl rfl (by decide) wire ?_)
  rw [Addr.load,wire.saved.slot_eq (List.mem_singleton_self _),arg]
  rfl

theorem Transition.keyDigits (step : Transition lib keyBatch.id 40 mem after)
    (std : Methods lib radix other) (outer : Outer a₀)
    (arg : mem (.localSlot 3) = .pointer a₀ none)
    (load : (switchingConfig a₀).load mem = some keyConfig) :
    after (.localSlot 49) = okValue 587 (.bits 13) := by
  have wire : Wired keyBatch.id 40 mem [.pointer (switchingConfig a₀) none] [] := by
    rw [←overwrite arg]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  exact radix.switching _ (step.receiver (fn := 947) std rfl rfl (by decide) wire
    ((wire.saved.load (a₀ := switchingConfig a₀) outer).trans load))

end Prelude

end Wiring

end Loop
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
