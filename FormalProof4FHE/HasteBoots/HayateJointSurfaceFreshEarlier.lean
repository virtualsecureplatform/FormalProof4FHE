module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshCertificate

@[expose] public section
/-! Prove earlier return slots precede the current program point, including at joins and loop exits. -/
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

theorem selection (top : i < count) (valid : p.Valid h cleanup i)
    (hit : Tick.call ref flag data ∈ p.notes i mark) :
    (∃ es, (site i ref).operands[ref.form]? = some es) ∧
      ((site i ref).once = true → prior i ref.letter = rank i p.number ∧
        records i p.number = true) := by
  have ok := (certified top valid).1
  have eq : label i p.number = some ref := marked valid top hit
  simp only [fits,eq,Bool.and_eq_true] at ok
  refine ⟨Option.isSome_iff_exists.mp ok.1,?_⟩
  intro once
  rw [records,eq]
  exact ⟨by simpa only [once,Bool.not_true,Bool.false_or,beq_iff_eq] using ok.2,once⟩

def Earlier (i j : Nat) (reg : Journal α) :=
  ∀ idx, reg idx ≠ none → prior i idx < rank i j

theorem initial (i j : Nat) : Earlier i j (α := α) (fun _ => none) :=
  fun _ bad => (bad rfl).elim

theorem Earlier.advance (top : i < count) (valid : p.Valid h cleanup i)
    (next : p.next = some dst) (seen : Earlier i p.number reg) :
    Earlier i dst (scan (methods i) reg (p.notes i span)) := by
  intro idx written
  have inc := progress top valid next
  rcases saved written with old | ⟨ref,_,hit,rfl,once⟩
  · exact lt_of_lt_of_le (seen idx old) (le_trans (Nat.le_add_right _ _) inc)
  obtain ⟨loc,new⟩ := (selection top valid hit).2 once
  rw [new] at inc
  rw [loc]
  exact inc

theorem Earlier.free (top : i < count) (valid : p.Valid h cleanup i)
    (hit : Tick.call ref flag data ∈ p.notes i mark)
    (seen : Earlier i p.number reg) (once : (site i ref).once = true) :
    reg ref.letter = none := by
  by_contra present
  exact (ne_of_lt (seen ref.letter present)) ((selection top valid hit).2 once).1

end Fresh
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
