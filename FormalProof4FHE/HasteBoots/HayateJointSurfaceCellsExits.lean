module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceCellsSteps

@[expose] public section
/-! Branch values in caller storage survive exits and actual return destinations. -/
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
namespace Cells
open HayateRustUllbcRelocate (value push)
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcEffects (Path)
open HayateRustUllbcWriteback (Updates)
variable {loans : List Path} {decl : Nat} {ev : Receipt}

def Cleanup (cleanup : Dispose) :=
  ∀ id mem v cs, cleanup id mem v = some cs → Admissible mem [v] cs

theorem dropped (safe : Cleanup cleanup) (ok : drop cleanup mem src i = some after) :
    Preserves mem after := by
  rw [drop] at ok
  obtain ⟨⟨v,t⟩,got,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨cs,clean,rest⟩ := Option.bind_eq_some_iff.mp ok
  exact (moved got).trans ((safe i t v cs clean).preserves rest)

theorem test_stable (ok : readBits mem cond = some (n,after)) : Preserves mem after := by
  obtain ⟨v,_,_,got⟩ := HayateRustUllbcExit.bits ok
  exact moved got

theorem left_stable (safe : Cleanup cleanup)
    (ok : leave cleanup false mem exit = some (pc,after)) : Preserves mem after := by
  cases exit with
  | abort => contradiction
  | ret =>
    rw [leave] at ok
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact .refl _
  | jump | call =>
    cases ok
    exact .refl _
  | drop =>
    rw [leave] at ok
    obtain ⟨_,drop,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact dropped safe drop
  | check => exact test_stable (HayateRustUllbcExit.asserted ok).2
  | bool =>
    rcases HayateRustUllbcExit.branch ok with ⟨read,_⟩ | ⟨read,_⟩ <;> exact test_stable read
  | switchInt =>
    obtain ⟨_,read,_⟩ := HayateRustUllbcExit.switch ok
    exact test_stable read


theorem Cleanup.safe (ok : Cleanup cleanup) : DropSafe cleanup :=
  fun _ _ _ _ run => (ok _ _ _ _ run).plain

theorem discards : Cleanup Parents.discard := by
  intro id mem v cs called
  cases called
  exact empty

/-- Only the foreign method needs a contract. Result plumbing and
nested ULLBC calls are handled by the evaluator. -/
def Foreign (lib : Imports S) :=
  ∀ i j x mem req ans y, lib.foreign i j x mem req = some (ans,y) →
    Admissible mem req.values ans.changes ∧
    (reference (siteHooks i j) = none → y = x)

structure Boundary (lib : Imports S) : Prop where
  foreign : Foreign lib
  cleanup : Cleanup lib.cleanup

theorem observed_call (ok : InvocationAt h i j x mem inv req current ans updated after y)
    (coded : coding i j inv = true) (safe : Admissible current req.values ans.changes) :
    Preserves mem after := by
  obtain ⟨d,target⟩ := addressable coded
  rw [direct_write target ok.placed]
  exact ((prepared ok.prepared).trans (safe.preserves ok.changed)).trans (local_write d _)

end Cells
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
