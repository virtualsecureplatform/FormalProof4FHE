module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceParentsBoxWrite

@[expose] public section
/-! Follow the two boxed v17 temporaries to their actual fresh cells. -/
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

theorem Fresh.kept {d : Nat} (fresh : Fresh m₀ mem d outerTy ptrTy)
    (kept : Wiring.Kept [d] mem after) : Fresh m₀ after d outerTy ptrTy := by
  obtain ⟨ℓ,extra,fields,vacant,handle⟩ := fresh
  exact ⟨ℓ,extra,fields,vacant,(kept.slot_eq (List.mem_singleton_self _)).trans handle⟩

theorem first_write (boxes : Boxes lib) (safe : Foreign lib)
    (path : History lib prefixed.id 475 m₀ mem (Existing m₀))
    (live : Existing m₀ mem) (step : Transition lib prefixed.id 475 mem after) :
    Existing m₀ after := by
  obtain ⟨_,start,walk⟩ := path.segment (srcPC := 454) (pcs := [454,462,468])
    nand_closed.2 (by decide) rfl
  obtain ⟨_,first,rest⟩ := walk.uncons
  have active := (first_box boxes start first).2
  have saved := walk_kept (keep := [523]) rest safe (by decide +kernel)
  obtain ⟨ℓ,extra,fields,empty,liveBox⟩ := active.kept saved
  apply box_initialized (idx := 2) (d := 879) safe step live liveBox empty rfl rfl
  · intro m h
    rw [←overwrite h]
    rfl
  intro m h
  rw [←overwrite h]
  rfl

theorem second_write (boxes : Boxes lib) (safe : Foreign lib)
    (path : History lib prefixed.id 507 m₀ mem (Existing m₀))
    (live : Existing m₀ mem) (step : Transition lib prefixed.id 507 mem after) :
    Existing m₀ after := by
  obtain ⟨_,start,walk⟩ := path.segment (srcPC := 498) (pcs := [498])
    nand_closed.2 (by decide) rfl
  obtain ⟨ℓ,extra,fields,empty,liveBox⟩ := (second_box boxes start walk.single).2
  apply box_initialized (idx := 3) (d := 880) safe step live liveBox empty rfl rfl
  · intro m h
    rw [←overwrite h]
    rfl
  intro m h
  rw [←overwrite h]
  rfl

theorem box_preserves (boxes : Boxes lib) (safe : Foreign lib)
    (pc : j ∈ boxSites) (path : History lib prefixed.id j m₀ mem (Existing m₀))
    (live : Existing m₀ mem) (step : Transition lib prefixed.id j mem after) :
    Existing m₀ after := by
  simp only [boxSites,List.mem_cons,List.not_mem_nil,or_false] at pc
  rcases pc with rfl | rfl | rfl | rfl
  · exact (first_box boxes live step).1
  · exact first_write boxes safe path live step
  · exact (second_box boxes live step).1
  exact second_write boxes safe path live step

end Parents
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
