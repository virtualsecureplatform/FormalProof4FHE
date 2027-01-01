module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceParentsProtected

@[expose] public section
/-! Derive proof, setup and NAND slice operands of the two batch rotations. -/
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

def ambient (k : Nat) (mem after : Heap) :=
  ∃ taken xs, Wiring.Kept [] mem taken ∧ after = enter k taken xs

theorem ambient.cell (copy : ambient k mem after) (cell : mem (.allocation ℓ) = packet) :
    after (.allocation (2*ℓ+1)) = value push packet := by
  obtain ⟨t,ys,kept,rfl⟩ := copy
  exact (mirror k t ys (.allocation ℓ)).trans
    (congrArg (value push) ((kept.allocations _).trans cell))

theorem ambient.load (copy : ambient k mem after) (outside : Wiring.Outer a₀)
    (loaded : a₀.load mem = some v) :
    (migrate push a₀).load after = some (value push v) := by
  obtain ⟨t,ys,kept,rfl⟩ := copy
  rw [(mirror k t ys).load,kept.load outside,loaded]
  rfl

structure Pass (k : Nat) (mem after : Heap) (key proof : Addr) : Prop where
  storage : ambient k mem after
  setup : after (.localSlot 2) = .pointer (migrate push key) none
  payload : after (.localSlot 4) = .pointer (migrate push proof) none

def mainAddress (a : Addr) := a.field (.adt 2 none) 2
def bundleAddress (decl : Nat) (a : Addr) := a.field (.adt decl none) 1

set_option maxHeartbeats 31000000 in
theorem Nested.batch16 (ok : Nested lib batch16.id 51 fused.id mem after)
    (safe : Foreign lib) (key : mem (.localSlot 2) = .pointer a₀ none)
    (proof : mem (.localSlot 4) = .pointer a₁ none) (gates : GateSlice k mem 3) :
    Pass fused.id mem after (mainAddress a₀) (bundleAddress 12 a₁) ∧ GateSlice k after 3 := by
  obtain ⟨endMem,prior,sent⟩ := ok
  have saved := walk_kept (keep := [2,3,4]) prior.batch16_path safe (by decide +kernel)
  obtain ⟨mid,t,ys,body,kept,out,args⟩ := sent.unpack (keep := []) rfl
  have setup : mid (.localSlot 53) = .pointer (mainAddress a₀) none := by
    apply body.extract (lo := 5) (len := 2) ((saved.slot_eq (by decide)).trans key) rfl
    intro m live
    rw [←overwrite live]
    rfl
  have data : mid (.localSlot 56) = .pointer (bundleAddress 12 a₁) none := by
    apply body.extract (lo := 11) (len := 2) ((saved.slot_eq (by decide)).trans proof) rfl
    intro m live
    rw [←overwrite live]
    rfl
  have stored : ambient fused.id mem after :=
    ⟨t,ys,(saved.thin (by simp)).trans kept,out⟩
  have link : Pass fused.id mem after (mainAddress a₀) (bundleAddress 12 a₁) :=
    ⟨stored,(args 1 53 rfl).trans (congrArg (value push) setup),
      (args 3 56 rfl).trans (congrArg (value push) data)⟩
  obtain ⟨addr,entry⟩ := gates
  have bounds := body.slice (lo := 8) (dst := 55) (a := 981) (b := 958) (c := 533) (e := 2527)
    ((saved.slot_eq (by decide)).trans entry) rfl rfl
  exact ⟨link,migrate push addr,(args 2 55 rfl).trans (congrArg (value push) bounds)⟩

set_option maxHeartbeats 31000000 in
theorem Nested.v16 (ok : Nested lib v16.id 51 direct.id mem after)
    (safe : Foreign lib) (key : mem (.localSlot 2) = .pointer a₀ none)
    (proof : mem (.localSlot 4) = .pointer a₁ none) :
    Pass direct.id mem after (mainAddress a₀) (bundleAddress 6 a₁) := by
  obtain ⟨endMem,prior,sent⟩ := ok
  have saved := walk_kept (keep := [2,3,4]) prior.v16_path safe (by decide +kernel)
  obtain ⟨mid,t,ys,body,kept,out,args⟩ := sent.unpack (keep := []) rfl
  have setup : mid (.localSlot 53) = .pointer (mainAddress a₀) none := by
    apply body.extract (lo := 5) (len := 2) ((saved.slot_eq (by decide)).trans key) rfl
    intro m live
    rw [←overwrite live]
    rfl
  have data : mid (.localSlot 56) = .pointer (bundleAddress 6 a₁) none := by
    apply body.extract (lo := 11) (len := 2) ((saved.slot_eq (by decide)).trans proof) rfl
    intro m live
    rw [←overwrite live]
    rfl
  have stored : ambient direct.id mem after :=
    ⟨t,ys,(saved.thin (by simp)).trans kept,out⟩
  have link : Pass direct.id mem after (mainAddress a₀) (bundleAddress 6 a₁) :=
    ⟨stored,(args 1 53 rfl).trans (congrArg (value push) setup),
      (args 3 56 rfl).trans (congrArg (value push) data)⟩
  exact link

set_option maxHeartbeats 31000000 in
theorem Nested.general (ok : Nested lib general.id 51 prefixed.id mem after)
    (safe : Foreign lib) (key : mem (.localSlot 2) = .pointer a₀ none)
    (proof : mem (.localSlot 4) = .pointer a₁ none) :
    Pass prefixed.id mem after (mainAddress a₀) (bundleAddress 13 a₁) := by
  obtain ⟨endMem,prior,sent⟩ := ok
  have saved := walk_kept (keep := [2,3,4]) prior.general_path safe (by decide +kernel)
  obtain ⟨mid,t,ys,body,kept,out,args⟩ := sent.unpack (keep := []) rfl
  have setup : mid (.localSlot 53) = .pointer (mainAddress a₀) none := by
    apply body.extract (lo := 5) (len := 2) ((saved.slot_eq (by decide)).trans key) rfl
    intro m live
    rw [←overwrite live]
    rfl
  have data : mid (.localSlot 56) = .pointer (bundleAddress 13 a₁) none := by
    apply body.extract (lo := 11) (len := 2) ((saved.slot_eq (by decide)).trans proof) rfl
    intro m live
    rw [←overwrite live]
    rfl
  have stored : ambient prefixed.id mem after :=
    ⟨t,ys,(saved.thin (by simp)).trans kept,out⟩
  have link : Pass prefixed.id mem after (mainAddress a₀) (bundleAddress 13 a₁) :=
    ⟨stored,(args 1 53 rfl).trans (congrArg (value push) setup),
      (args 3 56 rfl).trans (congrArg (value push) data)⟩
  exact link

end Parents
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
