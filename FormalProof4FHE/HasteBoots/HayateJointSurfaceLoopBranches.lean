module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLoopMasks

@[expose] public section
/-! Verify the actual result slots and branch polarity for the eight data tests and both iterator exits. -/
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
namespace Loop
variable {target src dst : Nat}
variable {dgm : Diagram} {reqs : Demand}
open HayateRustMir (Destinations)

abbrev Pins := Move → Nat
variable {pins : Pins} {arm : Arm}

def zeroArm (arm : Arm) (slot : Nat) :=
  arm.positive && arm.slot == slot && arm.tags == [0]

theorem zero_at {slot : Nat} (strong : zeroArm arm slot = true)
    (valid : arm.allows r) : r slot = 0 := by
  simp only [zeroArm,Bool.and_eq_true,beq_iff_eq] at strong
  simpa [Arm.allows,strong.1.1,strong.1.2,strong.2] using valid

def refers (slot dst : Nat) : Destinations → Bool
  | .choose arms => arms.all fun a => a.dst != dst || zeroArm a slot
  | _ => false

theorem references {which : Destinations}
    (path : Exit code b r which ts dst) (check : refers i dst which = true) :
    r i = 0 := by
  cases path with
  | goto => contradiction
  | branch _ seen ok =>
    have test := List.all_eq_true.mp check _ seen
    exact zero_at (by simpa using test) ok

def pinEdge (dgm : Diagram) (pins : Pins) (m : Method) (b : Block) : Nat → Bool
  | 0 => true
  | dst+1 =>
    let op := dgm.action b.number dst
    decide (op = .keep) || refers (pins op) (dst+1) (b.endOp.exits m.checked)

def pinned (dgm : Diagram) (pins : Pins) (i : Nat) : Bool :=
  (methods i).blocks.all fun b =>
    (outgoing (methods i) b).all (pinEdge dgm pins (methods i) b)

theorem reads (pinsOk : pinned dgm pins i = true)
    (valid : p.Valid h cleanup i) (top : i < count)
    (next : p.next = some dst) (active : dgm.action p.number dst ≠ .keep) :
    observe p.current (pins (dgm.action p.number dst)) = 0 := by
  have jump' := jump (MachineCode.start p.current) (exitOK valid.hit).1 valid.leaves
    (by rw [next]; simp) () (siteHooks i p.raw.number)
  dsimp only at jump'
  rw [valid.aligned.exit,result top,next] at jump'
  have exit : Exit (methods i) p.code (observe p.current)
      (p.code.endOp.exits (methods i).checked) _ (dst+1) := precise jump' ()
  have legal := List.all_eq_true.mp pinsOk _ (List.mem_of_find?_eq_some valid.project)
  have test := List.all_eq_true.mp legal _ (Exit_out exit)
  have num := (MachineCode.number valid.hit).symm.trans valid.aligned.number
  rw [pinEdge,←num] at test
  exact references exit (by simpa only [decide_eq_false active,Bool.false_or] using test)

def mainSlots : Pins
  | .test 0 => 100
  | .test 1 => 109
  | .test 2 => 117
  | .close => 98
  | _ => 0

def sideSlots : Pins
  | .test 0 => 128
  | .test 1 => 136
  | .close => 104
  | _ => 0

def prefixSlots : Pins
  | .test 0 => 95
  | .test 1 => 103
  | .test 2 => 118
  | _ => 0

set_option maxHeartbeats 90000000 in
theorem main_pins : pinned rotation mainSlots fused.id = true := by decide +kernel

set_option maxHeartbeats 90000000 in
theorem side_pins : pinned switching sideSlots keyBatch.id = true := by decide +kernel

set_option maxHeartbeats 90000000 in
theorem prefix_pins : pinned prefixScan prefixSlots prefixed.id = true := by decide +kernel

end Loop
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
