module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLoopRadixCalls

@[expose] public section
/-! Follow the successful Result arms to the three live digit counts. -/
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

theorem Transition.retained (step : Transition lib i j mem after)
    (safe : ReadOnly lib) (atStart : mem (.localSlot d) = v)
    (clearAt : clear [d] i j = true) : after (.localSlot d) = v :=
  ((step.kept safe clearAt).slot_eq (List.mem_singleton_self d)).trans atStart

theorem Walk.rot_digits (walk : Walk lib fused.id rotCfgPCs mem after)
    (std : Methods lib radix other) (outer : Outer cfg)
    (arg : mem (.localSlot 57) = .pointer cfg none)
    (load : cfg.load mem = some mainConfig) :
    after (.localSlot 68) = .bits 8 := by
  rw [show rotCfgPCs = [50,52,53,54,56,59,61,63,64] ++ rotDigitsPCs from rfl] at walk
  obtain ⟨_,part,tail⟩ := walk.split
  obtain ⟨_,beginning,part⟩ := part.uncons
  obtain ⟨n,u,config⟩ := beginning.rotDecomposition std outer arg load
  obtain ⟨_,pass,part⟩ := part.uncons
  obtain ⟨_,test,part⟩ := part.uncons
  have branch := test.retained std.safe (pass.rotControl config) rfl
  obtain ⟨_,extract,part⟩ := part.uncons
  obtain ⟨_,call,part⟩ := part.uncons
  have num := call.rotDigits std (extract.rotMove branch)
  obtain ⟨_,map,part⟩ := part.uncons
  obtain ⟨_,pass,part⟩ := part.uncons
  obtain ⟨_,test,last⟩ := part.uncons
  have tag := test.retained std.safe (pass.rotBranch (map.rotMapped num)) rfl
  exact ((tail.kept std.safe rotDigits_ok).slot_eq (List.mem_singleton_self _)).trans
    (last.single.rotRead tag)

theorem Walk.pre_digits (walk : Walk lib prefixed.id preCfgPCs mem after)
    (std : Methods lib radix other) (outer : Outer cfg)
    (arg : mem (.localSlot 37) = .pointer cfg none)
    (load : cfg.load mem = some mainConfig) :
    after (.localSlot 48) = .bits 8 := by
  rw [show preCfgPCs = [34,36,37,38,40,43,45,47,48] ++ preDigitsPCs from rfl] at walk
  obtain ⟨_,part,tail⟩ := walk.split
  obtain ⟨_,beginning,part⟩ := part.uncons
  obtain ⟨n,u,config⟩ := beginning.preDecomposition std outer arg load
  obtain ⟨_,pass,part⟩ := part.uncons
  obtain ⟨_,test,part⟩ := part.uncons
  have branch := test.retained std.safe (pass.preControl config) rfl
  obtain ⟨_,extract,part⟩ := part.uncons
  obtain ⟨_,call,part⟩ := part.uncons
  have num := call.preDigits std (extract.preMove branch)
  obtain ⟨_,map,part⟩ := part.uncons
  obtain ⟨_,pass,part⟩ := part.uncons
  obtain ⟨_,test,last⟩ := part.uncons
  have tag := test.retained std.safe (pass.preBranch (map.preMapped num)) rfl
  exact ((tail.kept std.safe preDigits_ok).slot_eq (List.mem_singleton_self _)).trans
    (last.single.preRead tag)

theorem Walk.key_digits (walk : Walk lib keyBatch.id ([40,44,46,47] ++ keyDigitsPCs) mem after)
    (std : Methods lib radix other) (outer : Outer a₀)
    (arg : mem (.localSlot 3) = .pointer a₀ none)
    (load : (switchingConfig a₀).load mem = some keyConfig) :
    after (.localSlot 47) = .bits 13 := by
  obtain ⟨_,first,tail⟩ := walk.split
  obtain ⟨_,call,part⟩ := first.uncons
  obtain ⟨_,pass,part⟩ := part.uncons
  obtain ⟨_,test,last⟩ := part.uncons
  have tag := test.retained std.safe (pass.keyBranch (call.keyDigits std outer arg load)) rfl
  exact ((tail.kept std.safe keyDigits_ok).slot_eq (List.mem_singleton_self _)).trans
    (last.single.keyRead tag)

end Prelude

end Wiring

end Loop
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
