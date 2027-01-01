module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLoopArguments

@[expose] public section
/-! Derive all three scan states from the incoming arguments of their role frames. -/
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

theorem Walk.rot_entered (walk : Walk lib fused.id rotPath mem after)
    (std : Methods lib radix other) (stable : Stable Q)
    (start : RotationStart Q mem) (gates : GateSlice k mem 3) :
    Rotation Q k after := by
  have held := walk.kept std.safe rotCell_ok
  have proof := stable.retains start.proof held
  have count := walk.rot_count std gates
  obtain ⟨a,ptr,out,read⟩ := start.setup
  rw [show rotPath = rotEntryPCs ++ 47 :: rotCfgPCs from rfl] at walk
  obtain ⟨_,entry,rest⟩ := walk.split
  obtain ⟨mid,set,tail⟩ := rest.uncons
  have prior := entry.kept std.safe rotEntry_ok
  have slot := set.rotConfig std.safe ((prior.slot_eq (by decide)).trans ptr)
  have kept := (prior.thin (other := []) (by simp)).trans (set.kept std.safe rfl)
  have current : (rotationConfig a).load mid = some mainConfig :=
    ((kept.load (a₀ := rotationConfig a) out).trans read)
  have h := tail.rot_digits std (cfg := rotationConfig a) out slot current
  exact ⟨proof,count,h,rotationConfig a,
    ((tail.kept std.safe rotCfg_ok).slot_eq (List.mem_singleton_self 57)).trans slot,
    out,main_dimension ((held.load (a₀ := rotationConfig a) out).trans read)⟩

theorem Walk.pre_entered (walk : Walk lib prefixed.id prePath mem after)
    (std : Methods lib radix other) (stable : Stable Q)
    (start : RotationStart Q mem) :
    Prefix Q after := by
  have held := walk.kept std.safe preCell_ok
  have proof := stable.retains start.proof held
  obtain ⟨a,ptr,out,read⟩ := start.setup
  rw [show prePath = preEntryPCs ++ 31 :: preCfgPCs from rfl] at walk
  obtain ⟨_,entry,rest⟩ := walk.split
  obtain ⟨mid,set,tail⟩ := rest.uncons
  have prior := entry.kept std.safe preEntry_ok
  have slot := set.preConfig std.safe ((prior.slot_eq (by decide)).trans ptr)
  have kept := (prior.thin (other := []) (by simp)).trans (set.kept std.safe rfl)
  have current : (rotationConfig a).load mid = some mainConfig :=
    ((kept.load (a₀ := rotationConfig a) out).trans read)
  have h := tail.pre_digits std (cfg := rotationConfig a) out slot current
  exact ⟨proof,h,rotationConfig a,
    ((tail.kept std.safe preCfg_ok).slot_eq (List.mem_singleton_self 37)).trans slot,
    out,main_dimension ((held.load (a₀ := rotationConfig a) out).trans read)⟩

theorem Walk.key_entered (walk : Walk lib keyBatch.id keyPath mem after)
    (std : Methods lib radix other) (stable : Stable Q)
    (start : SwitchStart Q k mem) : Switch Q k after := by
  have proof := stable.retains start.proof (walk.kept std.safe keyCell_ok)
  have count := walk.key_count std start.gates
  obtain ⟨a,ptr,out,read⟩ := start.setup
  rw [show keyPath = keyEntryPCs ++ ([40,44,46,47] ++ keyDigitsPCs) from rfl] at walk
  obtain ⟨_,entry,tail⟩ := walk.split
  have prior := entry.kept std.safe keyEntry_ok
  refine ⟨proof,count,tail.key_digits std out ((prior.slot_eq (by decide)).trans ptr) ?_⟩
  exact (prior.load (a₀ := switchingConfig a) out).trans read

/-- No observations after the beginning of the callee are required. -/
theorem Arguments.enters (args : Arguments Q k i mem)
    (run : Execution (handler lib fuel depth) lib.cleanup i post y (some 0) mem x ps)
    (std : Methods lib radix other) (stable : Stable Q) : Enters Q k i ps := by
  refine ⟨?_,?_,?_⟩
  · rintro rfl n m seen
    exact (rotPath_walk run seen).rot_entered std stable (args.1 rfl).1 (args.1 rfl).2
  · rintro rfl n m seen
    exact (prePath_walk run seen).pre_entered std stable (args.2.1 rfl)
  rintro rfl n m seen
  exact (keyPath_walk run seen).key_entered std stable (args.2.2 rfl)

end Prelude

end Wiring

end Loop
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
