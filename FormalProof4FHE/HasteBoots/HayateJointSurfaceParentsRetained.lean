module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceParentsLoanSites

@[expose] public section
/-! Prove preservation across both rotations, including loops and box allocation. -/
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

theorem batch_preserved (safe : Foreign lib) (drops : LocalDrops lib.cleanup)
    (prior : Before lib fused.id 369 mem after) : Existing mem after :=
  (Existing.refl mem).thenKept (prior.preserves safe drops batch_closed.1
    (by decide) rfl batch_covered (fun _ _ _ => batch_loans safe))

theorem nand_preserved (safe : Foreign lib) (drops : LocalDrops lib.cleanup) (boxes : Boxes lib)
    (prior : Before lib prefixed.id 519 mem after) : Existing mem after := by
  apply prior.existing safe drops nand_closed.1 (by decide) rfl nand_covered
  intro j m₀ m₁ site path earlier step
  rcases List.mem_append.mp site with loan | box
  · exact earlier.thenKept (nand_loans safe loan path.prior step)
  exact box_preserves boxes safe box path earlier step

def batchTail : List Nat := [369,373,377,381,385,389,393]
def nandTail : List Nat := [519,524,528,532,536,539,542]

/-- The original inputs remain live at the first use of the submitted
accumulator vector to prepare the downstream key-switch arguments. -/
theorem Nested.batchTail (nested : Nested lib fused.id 396 handoffs.id mem after)
    (safe : Foreign lib) (drops : LocalDrops lib.cleanup)
    (input : Main packet s mem) (live : packet ≠ .vacant) :
    ∃ beginTail endTail, Main packet s beginTail ∧
      Walk lib fused.id Parents.batchTail beginTail endTail ∧
      Sends fused.id 396 handoffs.id endTail after := by
  obtain ⟨m,prior,sent⟩ := nested
  obtain ⟨start,earlier,walk⟩ := prior.segment (srcPC := 369) (pcs := Parents.batchTail)
    batch_closed.2 (by decide) rfl
  exact ⟨start,m,input.kept live (batch_preserved safe drops earlier),walk,sent⟩

theorem Nested.nandTail (nested : Nested lib prefixed.id 545 handoffs.id mem after)
    (safe : Foreign lib) (drops : LocalDrops lib.cleanup) (boxes : Boxes lib)
    (input : Main packet s mem) (live : packet ≠ .vacant) :
    ∃ beginTail endTail, Main packet s beginTail ∧
      Walk lib prefixed.id Parents.nandTail beginTail endTail ∧
      Sends prefixed.id 545 handoffs.id endTail after := by
  obtain ⟨m,prior,sent⟩ := nested
  obtain ⟨start,earlier,walk⟩ := prior.segment (srcPC := 519) (pcs := Parents.nandTail)
    nand_closed.2 (by decide) rfl
  exact ⟨start,m,input.kept live (nand_preserved safe drops boxes earlier),walk,sent⟩

end Parents
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
