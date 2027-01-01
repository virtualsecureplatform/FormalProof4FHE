module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLoopLiveArguments

@[expose] public section
/-! Recover the two Rust configuration borrows and read post-block slots. -/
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

/-- Read the actual post-block slot in the ULLBC evaluator. This
uses the implementation dispatcher, including its Result interpreter. -/
def observedSlot (lib : Imports S) (i j d : Nat) (mem : Heap) (x : S)
    (fuel depth : Nat) : Option Datum := do
  let raw ← source i j
  let (_,after,_) ← block (handler lib fuel depth) lib.cleanup i raw mem x
  return after (.localSlot d)

theorem Transition.observed (tr : Transition lib i j mem after)
    (compute : ∀ x fuel depth, observedSlot lib i j d mem x fuel depth = some v) :
    after (.localSlot d) = v := by
  obtain ⟨p,fuel,depth,valid,rfl,rfl,rfl⟩ := tr
  specialize compute p.start fuel depth
  simp only [observedSlot,valid.hit,Option.bind_eq_bind,Option.bind_some,
    valid.executed,pure,Option.some.injEq] at compute
  exact compute

def keepRest (keep : List Nat) (n i j : Nat) :=
  (source i j).any fun b =>
    (b.body.drop n).all (Scratch.operation keep) && leavesSafe keep i j b.exit

def initialSteps (n i j : Nat) (mem : Heap) := do
  let b ← source i j
  localSteps (b.body.take n) mem

theorem Transition.initial (tr : Transition lib i j mem after) (safe : ReadOnly lib)
    (check : keepRest [d] n i j = true)
    (first : (initialSteps n i j mem).map (fun m => m (.localSlot d)) = some v) :
    after (.localSlot d) = v := by
  obtain ⟨p,fuel,depth,valid,rfl,rfl,rfl⟩ := tr
  obtain ⟨mid,init,last⟩ := Scratch.splitSteps (n := n) valid.localRun
  simp only [initialSteps,valid.hit,Option.bind_eq_bind,Option.bind_some,init,
    Option.map_some,Option.some.injEq] at first
  simp only [keepRest,valid.hit,Option.any_some,Bool.and_eq_true] at check
  have stable := (Scratch.locals_kept last check.1).trans
    (safe_leave safe check.2 valid.called valid.leaves)
  exact (stable.slot_eq (List.mem_singleton_self _) ).trans first

def rotationConfig (a : Addr) := Addr.field a (.adt 21 none) 0
def switchingConfig (a : Addr) := Addr.field a (.adt 68 none) 0

theorem Transition.rotConfig (tr : Transition lib fused.id 47 mem after)
    (safe : ReadOnly lib) (arg : mem (.localSlot 2) = .pointer a₀ none) :
    after (.localSlot 57) = .pointer (rotationConfig a₀) none := by
  apply tr.initial (n := 3) safe rfl
  rw [←overwrite arg]
  rfl

theorem Transition.preConfig (tr : Transition lib prefixed.id 31 mem after)
    (safe : ReadOnly lib) (arg : mem (.localSlot 2) = .pointer a₀ none) :
    after (.localSlot 37) = .pointer (rotationConfig a₀) none := by
  apply tr.initial (n := 3) safe rfl
  rw [←overwrite arg]
  rfl

def decomp (n u : Nat) := Datum.data 122 none [.bits 8,.bits n,.bits u]

def okValue (decl : Nat) (v : Datum) := Datum.data decl (some 0) [v]

end Prelude

end Wiring

end Loop
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
