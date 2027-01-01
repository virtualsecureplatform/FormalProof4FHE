module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceParentsBatch

@[expose] public section
/-! Trace the outer wired proof and the v17 wrapper through statement resolution. -/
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
namespace Parents
open Loop Loop.Wiring Loop.Wiring.Prelude
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcRelocate (value push)
variable {m₀ m₁ m₂ m₃ : Heap} {a₀ a₁ : Addr} {ev : Receipt} {P : Nat → Heap → Prop}
    {keep : List Nat} {pcs : List Nat}
open HayateRustUllbcEffects (base store_away)
open Scratch (unchanged take_kept writable operation direct prepared_kept write_kept)
variable {fn : Target} {scope : Nat → Bool} {pre : List Nat}
variable {a₂ a₃ : Addr} {ℓ : Nat} {packet : Datum}
open HayateRustUllbcRelocate renaming address → migrate

set_option maxHeartbeats 29000000 in
theorem Nested.wired (ok : Nested lib wired.id 14 v17.id mem after)
    (safe : Foreign lib) (key : mem (.localSlot 2) = .pointer a₀ none)
    (proof : mem (.localSlot 4) = .pointer a₁ none) :
    Pass v17.id mem after a₀ (bundleAddress 15 a₁) := by
  obtain ⟨endMem,prior,sent⟩ := ok
  have walk := prior.wired_path
  rw [show wiringPath = [0,2,4,6,7] ++ [10] from rfl] at walk
  obtain ⟨before,front,rest⟩ := walk.split
  have saved := walk_kept (keep := [2,4]) front safe (by decide +kernel)
  have held := retain (keep := [4]) rest.single safe rfl
  obtain ⟨blockEnd,first,kept⟩ := transfer (keep := [20]) rest.single safe rfl
  have input : blockEnd (.localSlot 20) = .pointer a₀ none := by
    apply first.extract (lo := 6) (len := 1) ((saved.slot_eq (by decide)).trans key) rfl
    intro m live
    rw [←overwrite live]
    rfl
  obtain ⟨mid,t,ys,body,quiet,out,args⟩ := sent.unpack (keep := []) rfl
  have loc := (saved.thin (by decide)).trans held
  have setup := ((body.kept (keep := [20]) rfl).slot_eq (by decide)).trans
    ((kept.slot_eq (by decide)).trans input)
  have data : mid (.localSlot 25) = .pointer (bundleAddress 15 a₁) none := by
    apply body.extract (lo := 4) (len := 2) ((loc.slot_eq (by decide)).trans proof) rfl
    intro m live
    rw [←overwrite live]
    rfl
  exact ⟨⟨t,ys,(loc.thin (by simp)).trans quiet,out⟩,
    (args 1 20 rfl).trans (congrArg (value push) setup),
    (args 3 25 rfl).trans (congrArg (value push) data)⟩

set_option maxHeartbeats 29000000 in
theorem Nested.v17 (ok : Nested lib v17.id 12 general.id mem after)
    (safe : Foreign lib) (key : mem (.localSlot 2) = .pointer a₀ none)
    (proof : mem (.localSlot 4) = .pointer a₁ none) :
    Pass general.id mem after a₀ a₁ := by
  obtain ⟨endMem,prior,sent⟩ := ok
  have walk := prior.v17_path
  rw [show nandPath = [0,2,4,5] ++ [8] from rfl] at walk
  obtain ⟨before,front,rest⟩ := walk.split
  have saved := walk_kept (keep := [2,4]) front safe (by decide +kernel)
  have held := retain (keep := [4]) rest.single safe rfl
  obtain ⟨blockEnd,first,kept⟩ := transfer (keep := [16]) rest.single safe rfl
  have input : blockEnd (.localSlot 16) = .pointer a₀ none := by
    apply first.extract (lo := 4) (len := 1) ((saved.slot_eq (by decide)).trans key) rfl
    intro m live
    rw [←overwrite live]
    rfl
  obtain ⟨mid,t,ys,body,quiet,out,args⟩ := sent.unpack (keep := []) rfl
  have loc := (saved.thin (by decide)).trans held
  have setup := ((body.kept (keep := [16]) rfl).slot_eq (by decide)).trans
    ((kept.slot_eq (by decide)).trans input)
  have data : mid (.localSlot 21) = .pointer a₁ none := by
    apply body.extract (lo := 3) (len := 1) ((loc.slot_eq (by decide)).trans proof) rfl
    intro m live
    rw [←overwrite live]
    rfl
  exact ⟨⟨t,ys,(loc.thin (by simp)).trans quiet,out⟩,
    (args 1 16 rfl).trans (congrArg (value push) setup),
    (args 3 21 rfl).trans (congrArg (value push) data)⟩

end Parents
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
