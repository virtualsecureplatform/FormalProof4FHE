module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLoopWords

@[expose] public section
/-! Replay the indirect setup read, both range discriminants and all three slice results at their concrete Rust slots. -/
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

variable {values : List Datum} {ty : Nat}

/-- The ring dimension is read indirectly, after three lifetime
operations and before slot 116 is initialized from the setup. -/
def ringMemory (mem : Heap) :=
  replace (replace (replace mem (.localSlot 111) .vacant)
    (.localSlot 115) .vacant) (.localSlot 116) .vacant

def ringField : Place :=
  .field (.deref (.slot 57 10808) 2597) (.adt 47 none) 0 533

def afterRing : List HayateRustUllbc.Step :=
  [.assign (.slot 115 533)
    (.binary .wrapMul (.lit (.uint .usize 2) 533) (.move (.slot 116 533))),
   .dead 116,.assign (.slot 109 1848)
    (.binary .ne (.move (.slot 110 533)) (.move (.slot 115 533)))]

theorem ring_compare (size : HayateRustUllbcHeap.read (ringMemory mem) ringField = some (.bits 1024))
    (row : Word mem 110 n) : signal fused.id 107 109 mem = some (unequal n 2048) := by
  let cmd : HayateRustUllbc.Step :=
    .assign (.slot 116 533) (.use (.copy ringField) true)
  have first : step (ringMemory mem) cmd = some (storeBits (ringMemory mem) 116 1024) := by
    simp only [cmd,step,evaluate,take,HayateRustUllbcHeap.operand,size,Option.bind_eq_bind,Option.bind_some]
    rfl
  change (do
    let last ← (do localSteps afterRing (← step (ringMemory mem) cmd))
    return observe last 109) = _
  rw [first,←row.store]
  rfl

theorem overwrite (eq : mem (.localSlot i) = v) : replace mem (.localSlot i) v = mem := by
  funext d
  by_cases h : d = .localSlot i
  · subst d;exact (root_eq ..).trans eq.symm
  exact away h

theorem iter_main (value : mem (.localSlot 95) = .data ty (some tag) values) :
    signal fused.id 86 98 mem = some tag := by
  rw [←overwrite value]
  rfl

theorem iter_key (value : mem (.localSlot 101) = .data ty (some tag) values) :
    signal keyBatch.id 95 104 mem = some tag := by
  rw [←overwrite value]
  rfl

theorem prefix_cols (value : mem (.localSlot 95) = .bits n) :
    signal prefixed.id 92 95 mem = some n := by
  rw [←overwrite value]
  rfl

theorem prefix_rows (value : mem (.localSlot 103) = .bits n) :
    signal prefixed.id 97 103 mem = some n := by
  rw [←overwrite value]
  rfl

theorem prefix_borrows (value : mem (.localSlot 118) = .bits n) :
    signal prefixed.id 104 118 mem = some n := by
  rw [←overwrite value]
  rfl

end Loop
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
