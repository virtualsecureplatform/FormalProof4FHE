module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceParentsReceivers

@[expose] public section
/-! Check the receiver of every private mutation in both rotations. -/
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

set_option maxHeartbeats 54000000 in
theorem batch_loans (safe : Foreign lib)
    (pc : j ∈ batchLoans) (seen : Before lib fused.id j m₀ mem)
    (tr : Transition lib fused.id j mem after) : Wiring.Kept [1,2,4] mem after := by
  simp only [batchLoans,List.mem_cons,List.not_mem_nil,or_false] at pc
  rcases pc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact immediate (d := 183) (idx := 5) (n := 0) (target := 145) tr
      rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  · exact delayed (srcPC := 196) (pcs := []) (d := 296) (idx := 9) (n := 0)
      (target := 145) seen tr safe batch_closed.2 (by decide) rfl rfl (fun _ => rfl)
      rfl rfl rfl rfl rfl rfl rfl rfl
  · exact immediate (d := 326) (idx := 13) (n := 0) (target := 145) tr
      rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  · exact closure tr
  · exact delayed (srcPC := 340) (pcs := [343]) (d := 562) (idx := 9) (n := 1)
      (target := 145) seen tr safe batch_closed.2 (by decide) rfl rfl (fun _ => rfl)
      rfl rfl rfl rfl rfl rfl rfl rfl
  · exact immediate (d := 547) (idx := 16) (n := 1) (target := 145) tr
      rfl rfl rfl rfl rfl (fun _ => rfl) rfl

set_option maxHeartbeats 54000000 in
theorem nand_loans (safe : Foreign lib)
    (pc : j ∈ nandLoans) (seen : Before lib prefixed.id j m₀ mem)
    (tr : Transition lib prefixed.id j mem after) : Wiring.Kept [1,2,4] mem after := by
  simp only [nandLoans,List.mem_cons,List.not_mem_nil,or_false] at pc
  rcases pc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact immediate (d := 203) (idx := 5) (n := 0) (target := 165) tr
      rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  · exact delayed (srcPC := 220) (pcs := []) (d := 316) (idx := 9) (n := 0)
      (target := 165) seen tr safe nand_closed.2 (by decide) rfl rfl (fun _ => rfl)
      rfl rfl rfl rfl rfl rfl rfl rfl
  · exact immediate (d := 346) (idx := 13) (n := 0) (target := 165) tr
      rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  · exact delayed (srcPC := 268) (pcs := [275]) (d := 363) (idx := 10) (n := 0)
      (target := 165) seen tr safe nand_closed.2 (by decide) rfl rfl (fun _ => rfl)
      rfl rfl rfl rfl rfl rfl rfl rfl
  · exact immediate (d := 387) (idx := 13) (n := 0) (target := 165) tr
      rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  · exact delayed (srcPC := 459) (pcs := [465]) (d := 714) (idx := 9) (n := 1)
      (target := 165) seen tr safe nand_closed.2 (by decide) rfl rfl (fun _ => rfl)
      rfl rfl rfl rfl rfl rfl rfl rfl
  · exact immediate (d := 699) (idx := 16) (n := 1) (target := 165) tr
      rfl rfl rfl rfl rfl (fun _ => rfl) rfl

end Parents
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
