module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLoopPlans

@[expose] public section
/-! Recover the initial range slot and exclude an exhausted iterator on each body edge. -/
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

namespace Scratch
open HayateRustUllbc (Operand)
variable {ty : Nat}

def plainStep (cleanup : Dispose) (i j : Nat) (mem : Heap) := do
  let b ← source i j
  if quiet b.exit then leave cleanup false (← localSteps b.body mem) b.exit else none

theorem Hop.plain (tr : Hop i j dst mem after)
    (no : (source i j).any (fun b => quiet b.exit) = true) :
    ∃ cleanup, plainStep cleanup i j mem = some (some dst,after) := by
  obtain ⟨_,lib,p,_,_,_,_,valid,rfl,loc,rfl,rfl⟩ := tr
  simp only [valid.hit,Option.any_some] at no
  refine ⟨lib.cleanup,?_⟩
  simp only [plainStep,valid.hit,Option.bind_eq_bind,Option.bind_some,no,ite_true,valid.localRun,
    ←quiet_frame valid.called no,valid.leaves,loc]

def resultMem (cleanup : Dispose) (i j : Nat) (mem : Heap) :=
  ((plainStep cleanup i j mem).getD (none,mem)).2

theorem Hop.start_rotation (tr : Hop fused.id 84 85 mem after)
    (init : mem (.localSlot 91) = StdLib.range 0 n) :
    Kept rotFixed mem after ∧ after (.localSlot 94) = StdLib.range 0 n := by
  obtain ⟨cleanup,step⟩ := tr.plain rfl
  have eq : resultMem cleanup fused.id 84 mem = after := by rw [resultMem,step];rfl
  rw [←eq,←overwrite init]
  exact ⟨⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩

theorem Hop.start_key (tr : Hop keyBatch.id 93 94 mem after)
    (init : mem (.localSlot 97) = StdLib.range 0 n) :
    Kept keyFixed mem after ∧ after (.localSlot 100) = StdLib.range 0 n := by
  obtain ⟨cleanup,step⟩ := tr.plain rfl
  have eq : resultMem cleanup keyBatch.id 93 mem = after := by rw [resultMem,step];rfl
  rw [←eq,←overwrite init]
  exact ⟨⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩

theorem Hop.rotation_exit (tr : Hop fused.id 86 88 mem after)
    (init : mem (.localSlot 95) = .data 169 (some 0) []) : False := by
  obtain ⟨cleanup,step⟩ := tr.plain rfl
  have eq : (plainStep cleanup fused.id 86 mem).map Prod.fst = some (some 87) := by
    rw [←overwrite init];rfl
  simp only [step,Option.map_some,Option.some.injEq] at eq
  contradiction

theorem Hop.key_exit (tr : Hop keyBatch.id 95 97 mem after)
    (init : mem (.localSlot 101) = .data 169 (some 0) []) : False := by
  obtain ⟨cleanup,step⟩ := tr.plain rfl
  have eq : (plainStep cleanup keyBatch.id 95 mem).map Prod.fst = some (some 96) := by
    rw [←overwrite init];rfl
  simp only [step,Option.map_some,Option.some.injEq] at eq
  contradiction

end Scratch

end Wiring

end Loop
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
