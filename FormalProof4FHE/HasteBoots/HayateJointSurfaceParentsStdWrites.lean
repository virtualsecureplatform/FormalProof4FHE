module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceParentsIterators

@[expose] public section
/-! Prove that the installed standard methods respect all checked write sets. -/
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
variable {outerTy ptrTy idx len target : Nat} {extra fields : List Datum}
open HayateRustUllbcEffects (Path)
open HayateRustUllbcWriteback (Updates)
variable {loans : List Path} {loan : Path}
variable {rows views : List Datum} {decl : Nat}

def validWrites (i j : Nat) (mem : Heap) (req : Request) (ans : Reply) :=
  ans.changes.all (localWrite (writableAt i j) mem req.values) = true

theorem iterator_path (hit : StdLib.site i j = some decl) (mon : monitored i = true)
    (changes : decl ∈ [158,569,570,571]) : ∃ d, receiverSlot i j = some d := by
  unfold StdLib.site at hit
  split at hit <;> try contradiction
  all_goals cases hit
  all_goals first | contradiction | exact ⟨_,rfl⟩

theorem inspect_writes (issued : Issued i j mem req) (pc : receiverSlot i j = some d)
    (ok : StdLib.inspect decl mem req.values = some ans) : validWrites i j mem req ans := by
  unfold StdLib.inspect at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  exact Bool.and_eq_true_iff.mpr ⟨receiver_write issued pc,rfl⟩

theorem advance_writes (issued : Issued i j mem req) (pc : receiverSlot i j = some d)
    (ok : StdLib.advance mem req.values = some ans) : validWrites i j mem req ans := by
  unfold StdLib.advance at ok
  split at ok <;> try contradiction
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  cases ok
  unfold StdLib.next
  split
  · exact Bool.and_eq_true_iff.mpr ⟨receiver_write issued pc,rfl⟩
  rfl

theorem slice_pure (ok : StdLib.sliceView mem xs = some ans) : ans.changes = [] := by
  unfold StdLib.sliceView at ok
  split at ok <;> try contradiction
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  cases ok
  rfl

theorem standard_writes (hit : StdLib.site i j = some decl) (mon : monitored i = true)
    (issued : Issued i j mem req)
    (ok : StdLib.apply decl mem req.values = some ans) : validWrites i j mem req ans := by
  unfold StdLib.apply at ok
  split at ok
  all_goals first
    | contradiction
    | exact inspect_writes issued (iterator_path hit mon (by decide)).choose_spec ok
    | exact advance_writes issued (iterator_path hit mon (by decide)).choose_spec ok
    | unfold validWrites;rw [slice_pure ok];rfl
    | (unfold StdLib.length at ok
       split at ok <;> try contradiction
       obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
       split at ok <;> try contradiction
       cases ok;rfl)
    | (unfold StdLib.index at ok
       split at ok <;> try contradiction
       obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
       split at ok <;> try contradiction
       split at ok <;> try contradiction
       cases ok;rfl)
    | (unfold StdLib.iter at ok;split at ok <;> try contradiction
       cases ok;rfl)
    | (split at ok <;> try contradiction
       cases ok;rfl)

end Parents
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
