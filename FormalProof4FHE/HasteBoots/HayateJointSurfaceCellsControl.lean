module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceCellsFixed

@[expose] public section
/-! Local control and transcript laws compose through the entire installed table. -/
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

open Loop Loop.Wiring Loop.Wiring.Prelude
open Erasure (Base Annotation instrument Note)
open Logged (Router Script)
open HayateRustCalls (Value)
open HayateDesign (Setup)
open InputIndexedOracle (World)
variable {T : Type} {obj : Setup → Bool → Value α} {setup : Setup} {w : World}
    {device : Imports (Base T)} {table : Router α T} {start stop : Base T}
    {radix : Radix} {other : Other} {actions : Parents.ParentMethods T}
    {mode : Logged.Method α T} {tagged : Note α}

/-- Check one method, including the annotation discarded by the
unlogged evaluator. Only a marked site may change the cursor or
emit any inputs. -/
def Law (i j : Nat) (start : Base T) (mem : Heap) (req : Request)
    (method : Logged.Method α T) :=
  ∀ obj setup w ans stop tag, method.Responds obj setup w start ans stop tag →
    Admissible mem req.values ans.changes ∧
      (reference (siteHooks i j) = none → stop = start ∧ tag = .ordinary [] [])

def Controlled (table : Router α T) :=
  ∀ i j x mem req, Law i j x mem req (table.select i j x mem req)

theorem rejected : Law i j start mem req (Logged.Method.reject (α := α)) := by
  intro obj setup w ans stop tag hit
  cases hit

theorem fixed {res : Option Reply}
    (safe : ∀ r, res = some r → Admissible mem req.values r.changes) :
    Law i j start mem req (StdLib.method (α := α) start res) := by
  cases res with
  | none => exact rejected
  | some r =>
    intro obj setup w ans stop tag hit
    obtain ⟨rfl,same,emptyLog⟩ := hit.unique Logged.Method.pure
    exact ⟨safe _ rfl,fun _ => ⟨same,emptyLog⟩⟩

theorem Controlled.standard (ok : Controlled table) : Controlled (StdLib.install table) := by
  intro i j x mem req
  unfold StdLib.install
  dsimp only
  split
  · split
    · split
      · exact fixed (fun _ h => standard_tags h)
      exact rejected
    exact rejected
  exact ok _ _ _ _ _

theorem Controlled.early (ok : Controlled table) (radix : Radix) (other : Other) :
    Controlled (Prelude.install radix other table) := by
  intro i j x mem req
  simp only [Prelude.install]
  split
  · exact fixed (fun _ h => early_tags h)
  exact ok _ _ _ _ _

theorem Controlled.middle (ok : Controlled table) : Controlled (Middle.install table) := by
  intro i j x mem req
  simp only [Middle.install]
  split
  · exact fixed (fun _ h => evaluate_tags h)
  exact ok.standard _ _ _ _ _

def LocalControl (α : Type) (actions : Parents.ParentMethods T) :=
  ∀ i j x mem req, Law i j x mem req (Parents.localMethod (α := α) actions i j x mem req)

theorem Controlled.parents (ok : Controlled table) (localOps : LocalControl α actions) :
    Controlled (Parents.withParents actions table) := by
  intro i j x mem req
  simp only [Parents.withParents]
  split
  · exact fixed (fun _ h => box_tags h)
  split
  · exact fixed (fun _ h => slice_tags h)
  split
  · exact localOps _ _ _ _ _
  exact ok _ _ _ _ _

theorem Controlled.installed (ok : Controlled table) (localOps : LocalControl α actions)
    (radix : Radix) (other : Other) :
    Controlled (Parents.scans radix other (Parents.withParents actions table)) :=
  ((ok.parents localOps).early radix other).middle

end Cells
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
