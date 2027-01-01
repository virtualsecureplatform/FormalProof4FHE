module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLoopDigitCounts

@[expose] public section
/-! State the original role arguments and derive the two live gate counts. -/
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

def Stable (Q : Cell) :=
  ∀ slots mem after ptr, Q mem ptr → Kept slots mem after → Q after ptr

def GateSlice (k : Nat) (mem : Heap) (slot : Nat) :=
  ∃ a, mem (.localSlot slot) = .pointer a (some k)

structure RotationStart (Q : Cell) (mem : Heap) : Prop where
  proof : Q mem (mem (.localSlot 4))
  setup : ∃ a, mem (.localSlot 2) = .pointer a none ∧ Outer a ∧
    (rotationConfig a).load mem = some mainConfig

structure SwitchStart (Q : Cell) (k : Nat) (mem : Heap) : Prop where
  proof : Q mem (mem (.localSlot 7))
  gates : GateSlice k mem 4
  setup : ∃ a, mem (.localSlot 3) = .pointer a none ∧ Outer a ∧
    (switchingConfig a).load mem = some keyConfig

def Arguments (Q : Cell) (k i : Nat) (mem : Heap) :=
  (i = fused.id → RotationStart Q mem ∧ GateSlice k mem 3) ∧
  (i = prefixed.id → RotationStart Q mem) ∧
  (i = keyBatch.id → SwitchStart Q k mem)

theorem Stable.retains (stable : Stable Q) (proof : Q mem (mem (.localSlot d)))
    (kept : Kept [d] mem after) : Q after (after (.localSlot d)) := by
  rw [kept.slot_eq (List.mem_singleton_self d)]
  exact stable _ _ _ _ proof kept

theorem main_dimension (load : cfg.load mem = some mainConfig) :
    (ring cfg).load mem = some (.bits 1024) := by
  rw [ring,Addr.load,load]
  rfl

theorem Walk.rot_count (trace : Walk lib fused.id rotPath mem after)
    (std : Methods lib radix other) (gates : GateSlice k mem 3) :
    after (.localSlot 11) = .bits k := by
  obtain ⟨a,input⟩ := gates
  rw [show rotPath = 0 :: 2 :: rotGatesPCs from rfl] at trace
  obtain ⟨_,first,trace⟩ := trace.uncons
  obtain ⟨_,second,rest⟩ := trace.uncons
  have arg := first.retained std.safe input rfl
  exact ((rest.kept std.safe rotGates_ok).slot_eq (List.mem_singleton_self _)).trans
    (second.rotLength std arg)

theorem Walk.key_count (trace : Walk lib keyBatch.id keyPath mem after)
    (std : Methods lib radix other) (gates : GateSlice k mem 4) :
    after (.localSlot 8) = .bits k := by
  obtain ⟨a,input⟩ := gates
  rw [show keyPath = 0 :: keyGatesPCs from rfl] at trace
  obtain ⟨_,first,rest⟩ := trace.uncons
  exact ((rest.kept std.safe keyGates_ok).slot_eq (List.mem_singleton_self _)).trans
    (first.keyLength std input)

end Prelude

end Wiring

end Loop
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
