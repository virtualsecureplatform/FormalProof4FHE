module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLoopEarlyCalls

@[expose] public section
/-! Compute the metadata and reborrow for both gate-count requests. -/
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

theorem rot_request (arg : mem (.localSlot 3) = .pointer a₀ (some k)) :
    Wired fused.id 2 mem [.pointer a₀ (some k)] [] := by
  let p := Datum.pointer a₀ (some k)
  let m := replace mem (.localSlot 3) p
  let mid := (initialSteps 4 fused.id 2 m).getD m
  let last := replace (replace mid (.localSlot 12) p) (.localSlot 12) .vacant
  have bound : front fused.id 2 m = some ([p],last) := by
    let inv : Invocation := ⟨.slot 11 533,.direct 151 "core::slice::impl::len",
      [.move (.slot 12 2635)]⟩
    change (do
      let x ← (do localSteps [] (← (do
        let (v,w) ← (if k ≤ k then some (p,mid) else none)
        write w (.slot 12 2635) v)))
      let (req,z) ← prepare x inv
      return (req.values,z)) = _
    rw [ite_eq_left (le_refl k)]
    rfl
  have eq : taken fused.id 2 m = last := by rw [taken,bound];rfl
  rw [←overwrite arg]
  constructor
  · exact bound.trans (congrArg (fun w => some ([p],w)) eq.symm)
  change Kept [] m (taken fused.id 2 m)
  rw [eq]
  exact ⟨fun _ => rfl,fun _ => rfl,rfl⟩

theorem Transition.rotLength (step : Transition lib fused.id 2 mem after)
    (std : Methods lib radix other) (arg : mem (.localSlot 3) = .pointer a₀ (some k)) :
    after (.localSlot 11) = .bits k :=
  (Option.some.inj (step.foreign (d := 11) (fn := 151) std rfl rfl (rot_request arg))).symm

theorem key_request (arg : mem (.localSlot 4) = .pointer a₀ (some k)) :
    Wired keyBatch.id 0 mem [.pointer a₀ (some k)] [] := by
  let p := Datum.pointer a₀ (some k)
  let m := replace mem (.localSlot 4) p
  let mid := (initialSteps 128 keyBatch.id 0 m).getD m
  let last := replace (replace mid (.localSlot 9) p) (.localSlot 9) .vacant
  have bound : front keyBatch.id 0 m = some ([p],last) := by
    let inv : Invocation := ⟨.slot 8 533,.direct 1073 "core::slice::impl::len",
      [.move (.slot 9 41387)]⟩
    change (do
      let x ← (do localSteps [] (← (do
        let (v,w) ← (if k ≤ k then some (p,mid) else none)
        write w (.slot 9 41387) v)))
      let (req,z) ← prepare x inv
      return (req.values,z)) = _
    rw [ite_eq_left (le_refl k)]
    rfl
  have eq : taken keyBatch.id 0 m = last := by rw [taken,bound];rfl
  rw [←overwrite arg]
  constructor
  · exact bound.trans (congrArg (fun w => some ([p],w)) eq.symm)
  change Kept [] m (taken keyBatch.id 0 m)
  rw [eq]
  exact ⟨fun _ => rfl,fun _ => rfl,rfl⟩

theorem Transition.keyLength (step : Transition lib keyBatch.id 0 mem after)
    (std : Methods lib radix other) (arg : mem (.localSlot 4) = .pointer a₀ (some k)) :
    after (.localSlot 8) = .bits k :=
  (Option.some.inj (step.foreign (d := 8) (fn := 1073) std rfl rfl (key_request arg))).symm

end Prelude

end Wiring

end Loop
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
