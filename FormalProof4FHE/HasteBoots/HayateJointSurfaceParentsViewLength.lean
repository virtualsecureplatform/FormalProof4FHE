module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceParentsFinalRows

@[expose] public section
/-! Prove the nested key count follows the submitted accumulator vector. -/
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

theorem views_length {vec : Nat} (tr : Transition lib i j mem after) (slices : Slicing lib)
    (input : ∃ views, mem (.localSlot vec) = .vector views ∧ views.length = k)
    (method : sliceFn i j = some 208) (pc : producer i j = some (d,208))
    (one : unary i j = true) (arg : carries i j 0 target = true)
    (safe : keeps [vec] i j = true) (apart : Parents.apart i j 20 2 2 target = true)
    (addr : ∀ m : Heap, readPart i j 20 2 target m = some (localPointer vec)) :
    after (.localSlot d) = .pointer (.root (.localSlot vec)) (some k) := by
  obtain ⟨views,value,rfl⟩ := input
  apply vec_received (rows := views) tr slices method (by decide) pc one arg
    (fun _ locals => locals.set apart addr) safe
  intro m kept
  rw [Addr.load,kept.slot_eq (List.mem_singleton_self _),value]
  rfl

theorem retain_views {vec : Nat} (walk : Walk lib i pcs mem after) (safe : Foreign lib)
    (protectedVec : pcs.all (preserves [vec] i) = true)
    (input : ∃ views, mem (.localSlot vec) = .vector views ∧ views.length = k) :
    ∃ views, after (.localSlot vec) = .vector views ∧ views.length = k := by
  obtain ⟨views,value,bound⟩ := input
  exact ⟨views,((walk_kept walk safe protectedVec).slot_eq (List.mem_singleton_self _)).trans value,
    bound⟩

theorem batch_length (walk : Walk lib fused.id batchTail mem after)
    (safe : Foreign lib) (slices : Slicing lib) (input : VectorAt 45 k mem) :
    GateSlice k after 595 := by
  rw [show batchTail = [369,373] ++ ([377,381] ++ [385,389,393]) from rfl] at walk
  obtain ⟨m,initial,walk⟩ := walk.split
  obtain ⟨_,pass,walk⟩ := walk.split
  obtain ⟨_,call,walk⟩ := walk.uncons
  have views := retain_views (vec := 578) pass safe rfl (batch_views initial slices input)
  have ptr := views_length (d := 596) (target := 597) call slices views
    rfl rfl rfl rfl rfl rfl (fun _ => rfl)
  obtain ⟨_,borrow,final⟩ := walk.uncons
  obtain ⟨_,locals,writes⟩ := transfer (keep := [595]) borrow safe rfl
  have saved := writes.trans (retain final.single safe rfl)
  have slice := locals.slice (lo := 0) (dst := 595) (a := 11815) (b := 108753) (c := 533) (e := 11812)
    ptr rfl rfl
  exact ⟨_,(saved.slot_eq (List.mem_singleton_self _)).trans slice⟩

theorem nand_length (walk : Walk lib prefixed.id nandTail mem after)
    (safe : Foreign lib) (slices : Slicing lib) (input : VectorAt 46 k mem) :
    GateSlice k after 747 := by
  rw [show nandTail = [519,524] ++ ([528,532] ++ [536,539,542]) from rfl] at walk
  obtain ⟨m,initial,walk⟩ := walk.split
  obtain ⟨_,pass,walk⟩ := walk.split
  obtain ⟨_,call,walk⟩ := walk.uncons
  have views := retain_views (vec := 730) pass safe rfl (nand_views initial slices input)
  have ptr := views_length (d := 748) (target := 749) call slices views
    rfl rfl rfl rfl rfl rfl (fun _ => rfl)
  obtain ⟨_,borrow,final⟩ := walk.uncons
  obtain ⟨_,locals,writes⟩ := transfer (keep := [747]) borrow safe rfl
  have saved := writes.trans (retain final.single safe rfl)
  have slice := locals.slice (lo := 0) (dst := 747) (a := 24427) (b := 108947) (c := 533) (e := 24424)
    ptr rfl rfl
  exact ⟨_,(saved.slot_eq (List.mem_singleton_self _)).trans slice⟩

end Parents
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
