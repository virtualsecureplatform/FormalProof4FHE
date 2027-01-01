module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceParentsSegment

@[expose] public section
/-! Separate mutable loans from ordinary steps on every path to key switching. -/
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

def disposable (id : Nat) := [338,453,455,482,1137].contains id

def LocalDrops (cleanup : Dispose) :=
  ∀ id mem v cs, disposable id = true → cleanup id mem v = some cs → cs = []

def light (i : Nat) (b : BasicBlock) :=
  b.body.all (operation [1,2,4]) &&
    match b.exit with
    | .drop p id .. => writable [1,2,4] p && disposable id
    | op => untouched [1,2,4] i b.number op

theorem light_exit (safety : Foreign lib) (drops : LocalDrops lib.cleanup)
    (check : (match exit with
    | .drop p id .. => writable [1,2,4] p && disposable id
    | op => untouched [1,2,4] i j op) = true)
    (body : AtExit i j mem exit)
    (obs : Observed (handler lib fuel depth) i j x mem exit current y event)
    (ok : leave lib.cleanup false current exit = some (pc,after)) :
    Wiring.Kept [1,2,4] mem after := by
  cases exit with
  | drop place id next unwind =>
    obtain ⟨whereAt,glue⟩ := Bool.and_eq_true_iff.mp check
    cases obs with
    | localOnly =>
      rw [leave] at ok
      obtain ⟨_,run,eq⟩ := Option.bind_eq_some_iff.mp ok
      cases eq
      rw [drop] at run
      obtain ⟨⟨v,t⟩,got,run⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨cs,cleanup,rest⟩ := Option.bind_eq_some_iff.mp run
      cases drops _ _ _ _ glue cleanup
      cases rest
      exact take_kept got whereAt
  | _ => exact leave_kept safety check body obs ok

def covers (i : Nat) (zone : Nat → Bool) (exceptions : List Nat) :=
  (sourceBody i).blocks.all fun raw =>
    !zone raw.number || exceptions.contains raw.number || light i raw

theorem Before.preserves {exceptions : List Nat}
    (seen : Before lib i dst mem after) (safety : Foreign lib) (drops : LocalDrops lib.cleanup)
    (closed : backwards i zone = true) (top : i < count) (stop : zone dst = true)
    (check : covers i zone exceptions = true)
    (privateCalls : ∀ j m₀ m₁, j ∈ exceptions → Before lib i j mem m₀ →
      Transition lib i j m₀ m₁ → Wiring.Kept [1,2,4] m₀ m₁) :
    Wiring.Kept [1,2,4] mem after := by
  apply seen.kept closed top stop
  intro j m₀ m₁ live before step
  by_cases loan : j ∈ exceptions
  · exact privateCalls j m₀ m₁ loan before step
  obtain ⟨p,fuel,depth,valid,rfl,rfl,rfl⟩ := step
  have ok := List.all_eq_true.mp check p.raw (List.mem_of_find?_eq_some valid.hit)
  simp only [light,number valid.hit,live,Bool.not_true,Bool.false_or,
    List.contains_eq_mem,decide_eq_false loan,Bool.and_eq_true] at ok
  exact (Scratch.locals_kept valid.localRun ok.1).trans
    (light_exit safety drops ok.2 ⟨_,_,valid.hit,valid.localRun,rfl⟩ valid.called valid.leaves)

end Parents
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
