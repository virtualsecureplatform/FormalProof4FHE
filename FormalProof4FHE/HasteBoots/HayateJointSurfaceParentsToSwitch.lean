module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceParentsKeyCall

@[expose] public section
/-! Prove both rotations hand the right proof and gate count to key switching. -/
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
variable {back : Incoming} {dst srcPC : Nat} {zone : Nat → Bool}
variable {outerTy ptrTy idx len target : Nat} {extra fields : List Datum}
open HayateRustUllbcEffects (Path)
open HayateRustUllbcWriteback (Updates)
variable {loans : List Path} {loan : Path}
variable {rows views : List Datum} {decl : Nat}

set_option maxHeartbeats 14000000 in
theorem batch_key (walk : Walk lib fused.id batchTail mem m₀)
    (sent : Sends fused.id 396 handoffs.id m₀ after)
    (safe : Foreign lib) (slices : Slicing lib) (input : Main packet s mem)
    (variant : s = .batch16) (fixed : value push packet = packet)
    (counted : Counted packet s k) : Switched packet s k after := by
  have ty : tagFor s = 45 := by rw [variant];rfl
  have lengths := batch_length walk safe slices (input.counted counted ty)
  obtain ⟨⟨a,ptr,cfg⟩,ℓ,cell,data⟩ := input
  have held := walk_kept (keep := [4]) walk safe (by decide +kernel)
  rw [show batchTail = [369,373,377,381] ++ [385,389,393] from rfl] at walk
  obtain ⟨_,first,walk⟩ := walk.split
  obtain ⟨_,view,rest⟩ := walk.uncons
  have heldKey := walk_kept (keep := [2]) first safe (by decide +kernel)
  obtain ⟨mid,body,exit⟩ := transfer (keep := [593]) view safe rfl
  have main : mid (.localSlot 593) = .pointer (switchAddress a) none := by
    apply body.extract (lo := 14) (len := 2) ((heldKey.slot_eq (by decide)).trans ptr) rfl
    intro m h
    rw [←overwrite h]
    rfl
  have result := ((exit.trans (walk_kept rest safe rfl)).slot_eq
    (List.mem_singleton_self _)).trans main
  have payload := (held.slot_eq (List.mem_singleton_self _)).trans data
  have toSwitch := key_sent (ty := 45) (f := 9) (d₃ := 607) sent result lengths payload
    rfl rfl rfl rfl rfl rfl (by intro m h;rw [←overwrite h];rfl)
  exact toSwitch.final (cfg.kept held) ((held.allocations _).trans cell) fixed
    (by rw [variant];rfl)

set_option maxHeartbeats 14000000 in
theorem nand_key (walk : Walk lib prefixed.id nandTail mem m₀)
    (sent : Sends prefixed.id 545 handoffs.id m₀ after)
    (safe : Foreign lib) (slices : Slicing lib) (input : Main packet s mem)
    (variant : PrefixSurface s) (fixed : value push packet = packet)
    (counted : Counted packet s k) : Switched packet s k after := by
  have ty : tagFor s = 46 := by rcases variant with rfl | rfl <;> rfl
  have lengths := nand_length walk safe slices (input.counted counted ty)
  obtain ⟨⟨a,ptr,cfg⟩,ℓ,cell,data⟩ := input
  have held := walk_kept (keep := [4]) walk safe (by decide +kernel)
  rw [show nandTail = [519,524,528,532] ++ [536,539,542] from rfl] at walk
  obtain ⟨_,first,walk⟩ := walk.split
  obtain ⟨_,view,rest⟩ := walk.uncons
  have heldKey := walk_kept (keep := [2]) first safe (by decide +kernel)
  obtain ⟨mid,body,exit⟩ := transfer (keep := [745]) view safe rfl
  have main : mid (.localSlot 745) = .pointer (switchAddress a) none := by
    apply body.extract (lo := 14) (len := 2) ((heldKey.slot_eq (by decide)).trans ptr) rfl
    intro m h
    rw [←overwrite h]
    rfl
  have result := ((exit.trans (walk_kept rest safe rfl)).slot_eq
    (List.mem_singleton_self _)).trans main
  have payload := (held.slot_eq (List.mem_singleton_self _)).trans data
  have toSwitch := key_sent (ty := 46) (f := 8) (d₃ := 759) sent result lengths payload
    rfl rfl rfl rfl rfl rfl (by intro m h;rw [←overwrite h];rfl)
  exact toSwitch.final (cfg.kept held) ((held.allocations _).trans cell) fixed
    (by rcases variant with rfl | rfl <;> rfl)

end Parents
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
