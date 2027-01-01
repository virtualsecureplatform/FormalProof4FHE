module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLoopArrivals

@[expose] public section
/-! Compose the entry imports with the row verifier and prove the three contracts. -/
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
variable {radix : Radix} {other : Other} {fn : Nat}

open Erasure (Base Annotation instrument)
open Logged (Method Router)
open HayateRustCalls (Value)
open HayateDesign (Setup)
open InputIndexedOracle (World)
variable {T : Type} {obj : Setup → Bool → Value α} {setup : Setup} {w : World}
    {device : Imports (Base T)} {table : Router α T} {start stop : Base T}

def separate (i j : Nat) :=
  !Scratch.middle i j && (StdLib.site i j).isNone

theorem separate_paths :
    rotPath.all (separate fused.id) = true ∧ prePath.all (separate prefixed.id) = true ∧
    keyPath.all (separate keyBatch.id) = true := by decide +kernel

theorem separate_single (i : Nat) :
    (singleReads i).all (separate i) = true := by
  unfold singleReads
  split <;> rfl

theorem no_overlap (hit : early i j = true) :
    Scratch.middle i j ≠ true ∧ StdLib.site i j = none := by
  have h : separate i j = true := by
    unfold early at hit
    split at hit
    · exact List.all_eq_true.mp separate_paths.1 j (by simpa using hit)
    · exact List.all_eq_true.mp separate_paths.2.1 j (by simpa using hit)
    · exact List.all_eq_true.mp separate_paths.2.2 j (by simpa using hit)
    exact List.all_eq_true.mp (separate_single i) j (by simpa using hit)
  simpa [separate] using h

def response (radix : Radix) (other : Other) (mem : Heap) (req : Request) :=
  match req.func with
  | .direct fn =>
    (primitive radix other fn mem req.values).map fun val => Reply.mk val []
  | _ => none

def install (radix : Radix) (other : Other) (table : Router α T) : Router α T where
  payload := table.payload
  cleanup := table.cleanup
  select i j x mem req :=
    if early i j then StdLib.method x (response radix other mem req)
    else table.select i j x mem req

theorem responds (ok : (Middle.install (install radix other table)).Handles obj setup w device)
    (hit : early i j = true) (call : device.foreign i j start mem req = some (ans,stop)) :
    response radix other mem req = some ans ∧ stop = start ∧
    (Middle.install (install radix other table)).note obj setup w i j start mem req ans stop =
      .ordinary [] [] := by
  obtain ⟨outside,absent⟩ := no_overlap hit
  refine Middle.silent ok call ?_
  simp only [Middle.install,StdLib.install,install,ite_eq_right outside,absent,hit,ite_true]

theorem realizes (ok : (Middle.install (install radix other table)).Handles obj setup w device) :
    Methods device radix other := by
  constructor
  · intro i j x mem req ans y hit call
    have h := (responds ok hit call).1
    unfold response at h
    split at h <;> try contradiction
    obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp h
    cases eq
    rfl
  intro i j fn x mem req ans y hit decl call
  have h := (responds ok hit call).1
  rw [response,decl] at h
  obtain ⟨_,ret,eq⟩ := Option.map_eq_some_iff.mp h
  cases eq
  exact ret

theorem Methods.instrumented (std : Methods device radix other) (note : Annotation α T) :
    Methods (instrument device note) radix other := by
  constructor
  · intro i j x mem req ans y hit call
    obtain ⟨⟨r,state⟩,h,eq⟩ := Option.map_eq_some_iff.mp call
    cases eq
    exact std.safe _ _ _ _ _ _ _ hit h
  intro i j fn x mem req ans y hit decl call
  obtain ⟨⟨r,state⟩,h,eq⟩ := Option.map_eq_some_iff.mp call
  cases eq
  exact std.value _ _ _ _ _ _ _ _ hit decl h

theorem all_imports (radix : Radix) (other : Other) (table : Router α T) :
    let reader := Middle.install (install radix other table)
    let device := reader.imports obj setup w
    Methods device radix other ∧ StdLib.Realizes device ∧ Protected device :=
  ⟨realizes (Middle.install (install radix other table)).handles,Middle.imports _⟩

end Prelude

end Wiring

end Loop
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
