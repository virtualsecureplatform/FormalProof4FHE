module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceParentsCoverage

@[expose] public section
/-! Check the Rust control-flow regions preceding accumulator slicing. -/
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

/-- Bit j marks block j in the backwards-closed region ending at
block 369. The two checks below validate the bitset and all exceptions. -/
def batchRegion (j : Nat) :=
  Nat.testBit 0x148449224cccd9b9dfcc6d917aa45e908445245aa548895eaab2a77f77ffffef6d49194a9bccd9429a537faa6a5a974b49edb6a4425 j

def batchLoans := [136,200,227,267,346,397]

def batchBack : Incoming
  | 200 => some 196
  | 343 => some 340
  | 346 => some 343
  | 373 => some 369
  | 377 => some 373
  | 381 => some 377
  | 385 => some 381
  | 389 => some 385
  | 393 => some 389
  | 396 => some 393
  | _ => none

set_option maxHeartbeats 170000000 in
theorem batch_closed :
    backwards fused.id batchRegion = true ∧ uniqueFrom fused.id batchBack = true := by
  decide +kernel

set_option maxHeartbeats 170000000 in
theorem batch_covered :
    covers fused.id batchRegion batchLoans = true := by
  decide +kernel

/-- Bit j marks block j in the backwards-closed region ending at
block 519. The two checks below validate the bitset and all exceptions. -/
def nandRegion (j : Nat) :=
  Nat.testBit 0x290892449266ccf0e8edb62e19b3cd553bf9989244afd8c1428a33337922d24974445491748895eaab2a77f77ffffef6d4a9115551244112bb6fd5fbdea554baa6a5a974b49a8425 j

def nandLoans := [168,224,251,279,288,472,546]

def boxSites := [454,475,498,507]

def nandBack : Incoming
  | 462 => some 454
  | 468 => some 462
  | 475 => some 468
  | 507 => some 498
  | 224 => some 220
  | 275 => some 268
  | 279 => some 275
  | 465 => some 459
  | 472 => some 465
  | 524 => some 519
  | 528 => some 524
  | 532 => some 528
  | 536 => some 532
  | 539 => some 536
  | 542 => some 539
  | 545 => some 542
  | _ => none

set_option maxHeartbeats 170000000 in
theorem nand_closed :
    backwards prefixed.id nandRegion = true ∧ uniqueFrom prefixed.id nandBack = true := by
  decide +kernel

set_option maxHeartbeats 170000000 in
theorem nand_covered :
    covers prefixed.id nandRegion (nandLoans ++ boxSites) = true := by
  decide +kernel

end Parents
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
