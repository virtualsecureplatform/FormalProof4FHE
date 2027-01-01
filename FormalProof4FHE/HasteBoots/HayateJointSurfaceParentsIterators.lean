module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceParentsProtected

@[expose] public section
/-! Check the actual receiver of each mutating iterator method. -/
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

def receiverSlot : Nat → Nat → Option Nat
  | 6,85 => some 94
  | 7,91 => some 97
  | 7,96 => some 105
  | 7,103 => some 120
  | _,_ => none

theorem Issued.first (run : Issued i j mem req) (moves : carries i j 0 d = true)
    (split : apart i j n k 2 d = true)
    (eval : ∀ m : Heap, readPart i j n k d m = some v) :
    req.values[0]? = some v := by
  obtain ⟨mid,inv,_,_,⟨raw,m,hit,steps,term⟩,call⟩ := run
  have body : Locals i j m mid := ⟨raw,hit,steps⟩
  have val := body.extract (v := m (.localSlot 2)) rfl split (fun m _ => eval m)
  simp only [carries,hit,Option.any_some,term,Bool.and_eq_true] at moves
  obtain ⟨_,_,current,resolved,moved⟩ := HayateRustUllbcCall.prepared call
  have dir := moves.1
  cases eq : inv.func <;> rw [eq] at resolved dir <;> try contradiction
  rw [←(Prod.mk.inj (Option.some.inj resolved)).2] at moved
  exact (moved_slot moved moves.2).trans (congrArg some val)

/-- The four mutating iterator sites in the two rotation bodies cannot
receive either argument as their mutable receiver. -/
theorem Issued.receiver (run : Issued i j mem req) (pc : receiverSlot i j = some d) :
    req.values[0]? = some (.pointer (.root (.localSlot d)) none) ∧ writableAt i j d = true := by
  unfold receiverSlot at pc
  split at pc <;> try contradiction
  · cases pc
    exact ⟨run.first (n := 3) (k := 2) (d := 96) rfl rfl (fun _ => rfl),rfl⟩
  · cases pc
    exact ⟨run.first (n := 0) (k := 1) (d := 96) rfl rfl (fun _ => rfl),rfl⟩
  · cases pc
    exact ⟨run.first (n := 0) (k := 1) (d := 104) rfl rfl (fun _ => rfl),rfl⟩
  cases pc
  exact ⟨run.first (n := 0) (k := 1) (d := 119) rfl rfl (fun _ => rfl),rfl⟩

/-- All three classical adapters pass the transcript in slot 31 as
the mutable receiver of the suite-label append at block 44. -/
theorem Issued.transcript_write (run : Issued i 44 mem req)
    (api : i = v16.id ∨ i = batch16.id ∨ i = general.id) :
    localWrite (writableAt i 44) mem req.values (.update (.arg 0) v) = true := by
  have ptr : req.values[0]? = some (.pointer (.root (.localSlot 31)) none) := by
    rcases api with rfl | rfl | rfl <;>
      exact run.first (n := 10) (k := 1) (d := 43) rfl rfl (fun _ => rfl)
  rw [localWrite,destination,follow,ptr]
  rcases api with rfl | rfl | rfl <;> rfl

theorem receiver_write (run : Issued i j mem req) (pc : receiverSlot i j = some d) :
    localWrite (writableAt i j) mem req.values (.update (.arg 0) v) = true := by
  obtain ⟨hit,allowed⟩ := run.receiver pc
  rw [localWrite,destination,follow,hit]
  exact allowed

end Parents
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
