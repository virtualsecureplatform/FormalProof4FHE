module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLoopEarlyResult

@[expose] public section
/-! Isolate the length and typed radix imports needed before a scan. -/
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

namespace Wiring
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcEffects (base)
variable {a₀ a₁ : Addr} {keep : List Nat} {m₀ m₁ m₂ : Heap}

namespace Prelude
variable {Q : Cell} {left : Bool} {root cfg : Addr}
open HayateRustVerifiers (role gates packet)
open Scratch (RotationData SwitchData Protected)
open HayateRustCalls (Value)

open Scratch (unchanged)
variable {back : Incoming} {pcs rest pre : List Nat} {origin : Heap}

def mainConfig := Datum.data 47 none [.bits 1024,.bits 728,.bits 8,.bits 5,.bits 1,.bits 1]
def keyConfig := Datum.data 243 none [.bits 1024,.bits 728,.bits 5,.bits 1]

/-- Only the successful responses matter. The Aeneas implementation
can use the entire decomposition length and repetition count. -/
structure Radix where
  apply : Nat → Datum → Option Datum
  config : ∀ v, apply 78 mainConfig = some v → ∃ n u, v = okValue 124 (decomp n u)
  digits : ∀ n u v, apply 80 (decomp n u) = some v → v = okValue 127 (.bits 8)
  switching : ∀ v, apply 947 keyConfig = some v → v = okValue 587 (.bits 13)

abbrev Other := Nat → Heap → List Datum → Option Datum

def sliceLength : List Datum → Option Datum
  | [.pointer _ (some n)] => some (.bits n)
  | _ => none

def readReceiver (mem : Heap) : List Datum → Option Datum
  | [.pointer ptr none] => ptr.load mem
  | _ => none

def primitive (radix : Radix) (other : Other) (fn : Nat) (mem : Heap) (xs : List Datum) :=
  match fn with
  | 151 | 236 | 291 | 567 | 1073 => sliceLength xs
  | 97 => (StdLib.sliceView mem xs).map Reply.value
  | 86 | 152 | 153 | 154 | 155 | 164 | 1074 =>
    (StdLib.length mem xs).map Reply.value
  | 78 | 80 | 947 => (readReceiver mem xs).bind (radix.apply fn)
  | _ => other fn mem xs

variable {radix : Radix} {other : Other} {fn : Nat}

structure Methods (lib : Imports S) (radix : Radix) (other : Other) : Prop where
  safe : ReadOnly lib
  value : ∀ i j fn x mem req ans y, early i j = true → req.func = .direct fn →
    lib.foreign i j x mem req = some (ans,y) →
    primitive radix other fn mem req.values = some ans.value

theorem Transition.foreign (step : Transition lib i j mem after)
    (methods : Methods lib radix other) (pos : early i j = true)
    (pc : producer i j = some (d,fn)) (wired : Wired i j mem xs keep) :
    primitive radix other fn (taken i j mem) xs = some (after (.localSlot d)) := by
  obtain ⟨p,fuel,depth,ok,rfl,rfl,rfl⟩ := step
  obtain ⟨r,event,name,result,_,slot⟩ := produced pc ok rfl
  obtain ⟨values,_⟩ := wired.live ok rfl event
  have run := ok.called
  rw [event] at run
  obtain ⟨⟨_,_,kind⟩,inv⟩ := run.visible
  have arg := wired.args_eq
  simp only [front,ok.hit,Option.bind_eq_bind,Option.bind_some,kind,ok.localRun,
    inv.prepared,pure,Option.some.injEq,Prod.mk.injEq] at arg
  rw [←arg.2,←values,slot]
  exact methods.value _ _ _ _ _ _ _ _ pos name result

theorem Transition.receiver (step : Transition lib i j mem after)
    (methods : Methods lib radix other) (pos : early i j = true)
    (pc : producer i j = some (d,fn)) (active : fn ∈ [78,80,947])
    (wired : Wired i j mem [.pointer a₀ none] keep)
    (held : a₀.load (taken i j mem) = some v) :
    radix.apply fn v = some (after (.localSlot d)) := by
  have h := step.foreign methods pos pc wired
  simp only [List.mem_cons,List.not_mem_nil,or_false] at active
  rcases active with rfl | rfl | rfl <;>
    simpa only [primitive,readReceiver,held,Option.bind_some] using h

end Prelude

end Wiring

end Loop
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
