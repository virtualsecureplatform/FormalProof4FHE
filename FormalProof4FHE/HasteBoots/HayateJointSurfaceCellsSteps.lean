module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceCellsMoves

@[expose] public section
/-! No local statement can install a new branch value in a caller's storage. -/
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

theorem binary_preserves (ok : binary mem expr x₀ x₁ = some (v,after)) :
    Preserves mem after := by
  rw [binary] at ok
  obtain ⟨⟨_,_⟩,left,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨_,_⟩,right,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  exact (moved left).trans (moved right)

theorem borrowed {place : Place} (ok : borrow mem place arg = some (v,after)) :
    Preserves mem after := by
  rw [borrow] at ok
  obtain ⟨addr,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨md,_⟩,read,ok⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at ok
  split at ok <;> try contradiction
  · cases ok; exact moved read
  split at ok
  · split at ok <;> first | contradiction | cases ok;exact moved read
  cases ok
  exact moved read

theorem evaluated (ok : evaluate mem rhs = some (v,after)) : Preserves mem after := by
  cases rhs <;> rw [evaluate] at ok
  · exact moved ok
  · exact borrowed ok
  · exact borrowed ok
  · exact binary_preserves ok
  · obtain ⟨⟨_,_⟩,move,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact moved move
  · obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact .refl _
  · obtain ⟨⟨_,_⟩,all,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact movedAll all
  obtain ⟨⟨_,_⟩,move,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  exact moved move

theorem assign_target {target : Place}
    (checked : localTarget (.assign target rhs) = true)
    (ok : write mem target v = some after) : Preserves mem after := by
  cases target with
  | slot d ty =>
    rw [direct_write (d := d) rfl ok]
    exact local_write _ _
  | field parent form k ty =>
    rw [write] at ok
    obtain ⟨ptr,addr,changed⟩ := Option.bind_eq_some_iff.mp ok
    rw [address] at addr
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp addr
    cases eq
    exact fun loc _ => cell_store loc changed (by intros;contradiction)
  | _ => contradiction

theorem assignment_safe (checked : localTarget st = true)
    (ok : step mem st = some after) : Preserves mem after := by
  cases st with
  | live | dead => cases ok;exact local_write _ _
  | mention => cases ok;exact .refl _
  | assign dst rhs =>
    rw [step] at ok
    obtain ⟨⟨v,mid⟩,eval,write⟩ := Option.bind_eq_some_iff.mp ok
    exact (evaluated eval).trans (assign_target checked write)

theorem statements (checked : ss.all localTarget = true)
    (ok : localSteps ss mem = some after) : Preserves mem after := by
  induction ss generalizing mem with
  | nil => cases ok;exact .refl _
  | cons st ss ih =>
    obtain ⟨_,head,tail⟩ := local_steps ok
    obtain ⟨ok,rest⟩ := Bool.and_eq_true_iff.mp checked
    exact (assignment_safe ok head).trans (ih rest tail)

theorem local_body (top : i < count) (hit : source i j = some raw)
    (ok : localSteps raw.body mem = some after) : Preserves mem after :=
  statements (local_targets top hit) ok

end Cells
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
