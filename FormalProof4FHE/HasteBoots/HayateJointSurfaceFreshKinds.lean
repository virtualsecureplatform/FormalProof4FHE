module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshPrivate

@[expose] public section
/-! Resolve all foreign markers into the two deferred verifier sites, ordinary imports, or silent MIR facts. -/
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
namespace Fresh
variable {dst idx : Nat} {span : HayateRustRun.Span α S}
    {pre restSteps : List (Passage S)}

variable {name : String}

abbrev port := Cells.deferred

def correctKind (i j : Nat) (name : String) :=
  if (reference (siteHooks i j)).isSome then
    name != "mir::return" && ((name == verifyProjected) == port i j)
  else
    name != verifyProjected && decide (name ∉ primitiveNames)

def kindAt (i : Nat) (b : Block) :=
  match label i b.number with
  | some ref =>
    match (site i ref).target with
    | .body _ => true
    | .foreign name => correctKind i b.number name
  | none => true

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 99000 in
theorem kinds :
    (List.range count).all (fun i => (methods i).blocks.all (kindAt i)) = true := by
  decide +kernel

theorem kind (top : i < count) (valid : p.Valid h cleanup i)
    (hit : Tick.call ref flag data ∈ p.notes i mark) (dest : (site i ref).target = .foreign name) :
    correctKind i p.number name = true := by
  have info := List.all_eq_true.mp (List.all_eq_true.mp kinds i (List.mem_range.mpr top))
    p.code (List.mem_of_find?_eq_some valid.project)
  have eq := (MachineCode.number valid.hit).symm.trans valid.aligned.number
  have written : label i p.number = some ref := marked valid top hit
  simpa only [kindAt,←eq,written,dest] using info

theorem active {other : SiteRef} (mark : marker hook = some ref)
    (used : reference hook = some other) : other = ref :=
  Option.some.inj ((from_reference used).symm.trans mark)

theorem no_io (valid : p.Valid h cleanup i) (top : i < count)
    (markedAt : marker (siteHooks i p.number) = some ref)
    (idle : reference (siteHooks i p.number) = none) :
    p.stop = p.start := by
  have observed := valid.called
  cases hit : p.event with
  | none =>
    rw [hit] at observed
    exact observed.absent.2.2
  | some ev =>
    rw [hit] at observed
    obtain ⟨⟨_,_,invoked⟩,_⟩ := observed.visible
    have coded := (Bool.and_eq_true_iff.mp (coherent top valid.hit invoked)).2
    cases kind : siteHooks i p.number <;>
      rw [kind] at markedAt idle coded <;> contradiction

end Fresh
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
