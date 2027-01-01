module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceParentsEffects

@[expose] public section
/-! Prove preservation during the public calls, including their imported methods. -/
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

def untouched (keep : List Nat) (i j : Nat) : End → Bool
  | .call inv .. => direct inv.func && inv.args.all (Scratch.allowed keep) &&
    writable keep inv.dest && privatePure i j inv.func && outside keep i j
  | .check test .. => Scratch.allowed keep test
  | e => Scratch.finish keep i j e

theorem leave_kept (safety : Foreign lib) (check : untouched keep i j exit = true)
    (body : AtExit i j mem exit)
    (obs : Observed (handler lib fuel depth) i j x mem exit current y event)
    (ok : leave lib.cleanup false current exit = some (pc,after)) :
    Wiring.Kept keep mem after := by
  cases obs with
  | localOnly _ no =>
    cases exit with
    | call => contradiction
    | check =>
      obtain ⟨_,_,_,got⟩ := HayateRustUllbcExit.bits (HayateRustUllbcExit.asserted ok).2
      exact take_kept got check
    | _ => exact Scratch.local_leave (i := i) (j := j) no check ok
  | invoked _ _ _ seen =>
    cases ok
    simp only [untouched,Bool.and_eq_true] at check
    obtain ⟨⟨⟨⟨plain,moved⟩,localOnly⟩,call⟩,safe⟩ := check
    exact ((prepared_kept seen.prepared plain moved).trans
      (foreign_effect safety call safe ⟨_,_,_,_,body,seen.prepared⟩ seen)).trans (write_kept seen.placed localOnly)

def preserves (keep : List Nat) (i j : Nat) :=
  (source i j).any fun b => b.body.all (operation keep) && untouched keep i j b.exit

theorem retain (tr : Transition lib i j mem after) (safe : Foreign lib)
    (check : preserves keep i j = true) : Wiring.Kept keep mem after := by
  obtain ⟨p,fuel,depth,valid,rfl,rfl,rfl⟩ := tr
  simp only [preserves,valid.hit,Option.any_some,Bool.and_eq_true] at check
  exact (Scratch.locals_kept valid.localRun check.1).trans
    (leave_kept safe check.2 ⟨_,_,valid.hit,valid.localRun,rfl⟩ valid.called valid.leaves)

theorem walk_kept (walk : Walk lib i pcs mem after) (safe : Foreign lib)
    (check : pcs.all (preserves keep i) = true) : Wiring.Kept keep mem after := by
  induction walk with
  | nil => exact unchanged ..
  | cons first _ ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp check
    exact (retain first safe head).trans (ih tail)

def later (keep : List Nat) (i j : Nat) :=
  (source i j).any fun b => untouched keep i j b.exit

theorem transfer (tr : Transition lib i j mem after) (safe : Foreign lib)
    (check : later keep i j = true) :
    ∃ middle, Locals i j mem middle ∧ Wiring.Kept keep middle after := by
  obtain ⟨p,fuel,depth,valid,rfl,rfl,rfl⟩ := tr
  simp only [later,valid.hit,Option.any_some] at check
  exact ⟨_,⟨_,valid.hit,valid.localRun⟩,leave_kept safe check ⟨_,_,valid.hit,valid.localRun,rfl⟩ valid.called valid.leaves⟩

end Parents
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
