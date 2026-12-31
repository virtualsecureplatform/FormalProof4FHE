module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceBodySteps

@[expose] public section
/-! Run the projected crate's constant initializers on a fresh heap, including the temporary arrays and the unsizing casts for the two context domains. -/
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

namespace Statics

def string (s : String) : Datum := .pointer (.staticText s) (some s.utf8ByteSize)

/-- Physical global slots after promoting immutable byte slices. -/
def global : Nat → Datum
  | 4 => .bits 0xFFFFFFFF00000001
  | 5 => .bits 6
  | 7 => .bits 16
  | 17 => string "shake256-512-v1"
  | 41 => .bits 17
  | 96 => string "hayate/prs/accumulator/v1"
  | 160 => string "hayate/prs/relation/v1"
  | 279 => .bits (2^64-1)
  | _ => .vacant

def zero : Heap := fun _ => .vacant

def initHeap (g : Nat) : Option Heap := do localSteps (← initializerSteps g) zero

def seen (mem : Heap) (v : Datum) : Option Datum :=
  match v.target with
  | none => v.present
  | some ptr => ptr.load mem

def actual (g : Nat) : Option Datum := do
  let mem ← initHeap g
  seen mem (mem (.localSlot 0))

theorem version16 : actual 7 = some (.bits 16) := by rfl

theorem version17 : actual 41 = some (.bits 17) := by rfl

theorem suite : actual 17 = some (.array (HayateRustUllbcHeap.textBytes "shake256-512-v1")) := by
  rfl

set_option maxHeartbeats 10000000 in
theorem accumulator :
    actual 96 = some (.array (HayateRustUllbcHeap.textBytes "hayate/prs/accumulator/v1")) := by
  rfl

set_option maxHeartbeats 10000000 in
theorem relation :
    actual 160 = some (.array (HayateRustUllbcHeap.textBytes "hayate/prs/relation/v1")) := by
  rfl

theorem promoted (mem : Heap) {g : Nat} (h : g ∈ [7,17,41,96,160]) :
    actual g = seen mem (global g) := by
  simp at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact version16
  · exact suite
  · exact version17
  · exact accumulator
  · exact relation

end Statics

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
