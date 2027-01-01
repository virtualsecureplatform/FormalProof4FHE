module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceCellsExits

@[expose] public section
/-! Read a branch value through a moved caller reference in the callee's final heap. -/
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
namespace Cells
open HayateRustUllbcRelocate (value push)
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcEffects (Path)
open HayateRustUllbcWriteback (Updates)
variable {loans : List Path} {decl : Nat} {ev : Receipt}

theorem relocate (v : Datum) : tagOrBits (value push v) = tagOrBits v := by
  cases v with
  | data _ variant _ => cases variant <;> rfl
  | _ => rfl

theorem Preserves.readback (safe : Preserves (enter i mem xs) post)
    (got : (HayateRustUllbcRelocate.address push (.root slot)).load post = some v)
    (seen : tagOrBits v = some n) : tagOrBits (mem slot) = some n := by
  have cell : post (push slot) = v := present got
  have eq := safe (push slot) (HayateRustUllbcRelocate.outer_push slot) n (cell.symm ▸ seen)
  rw [mirror i mem xs slot,relocate] at eq
  exact eq

theorem Preserves.clear (safe : Preserves (enter i mem xs) post) :
    Blocks.clear mem xs post loans :=
  fun _ _ _ _ _ got _ seen => safe.readback got seen

/-- Resolve each mutable argument before the call, retrieve its
relocated value from the return heap, and export it. This includes
reference fields inside closure captures and overlapping arguments. -/
theorem Preserves.updates (safe : Preserves (enter i mem xs) post)
    (written : Updates mem xs post loans cs) : Admissible mem xs cs := by
  induction written with
  | nil => exact empty
  | @cons path c ps cs head _ ih =>
    intro loc change member target n seen
    rcases List.mem_cons.mp member with rfl|tail
    · obtain ⟨a,v,ref,got,rfl⟩ := head
      have eq := Option.some.inj (ref.symm.trans target)
      subst a
      exact safe.readback got (by rw [relocate];exact seen)
    exact ih loc change tail target n seen

theorem Preserves.reply (safe : Preserves (enter i mem xs) post)
    (out : MachineCode.reply i mem xs post = some ans) : Admissible mem xs ans.changes :=
  safe.updates (reply_iff.mp out).2

end Cells
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
