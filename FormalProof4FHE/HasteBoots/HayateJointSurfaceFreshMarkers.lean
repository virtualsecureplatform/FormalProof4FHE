module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceCellsServices

@[expose] public section
/-! Recover a saved journal slot from the actual emitted call and its ULLBC hook. -/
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

/-- A single result slot may be assigned by a call, a comparison,
a return, or a final test. The projection uses the same site reference
to select the operand form in each case. -/
def marker : Hook → Option SiteRef
  | .comparison ref | .result ref | .trailer ref => some ref
  | hook => reference hook

theorem from_reference (h : reference hook = some ref) : marker hook = some ref := by
  cases hook <;> first | contradiction | exact h

theorem marked (valid : p.Valid h cleanup i) (top : i < count)
    (seen : Tick.call ref flag data ∈ p.notes i mark) :
    marker (siteHooks i p.number) = some ref := by
  rw [Passage.notes,List.mem_append,List.mem_append] at seen
  rcases seen with (localEvent | call) | final
  · rw [local_site localEvent]
    rfl
  · rcases op_site valid top call with real | ret
    · exact from_reference real
    rw [ret]
    rfl
  rw [Passage.controls,leaveReports,List.mem_append] at final
  rcases final with test | trailer
  · obtain ⟨_,_,bad⟩ := List.mem_map.mp test
    contradiction
  rw [last_site valid trailer]
  rfl

/-- A nonempty journal slot comes from the entering journal or
an earlier successful call which saves that exact letter. -/
theorem saved {ticks : StepsOf α S} (found : scan code reg ticks idx ≠ none) :
    reg idx ≠ none ∨ ∃ ref span, Tick.call ref true span ∈ ticks ∧ ref.letter = idx ∧
      (code.sites ref.letter).once = true := by
  induction ticks generalizing reg with
  | nil => exact .inl found
  | cons tick ticks ih =>
    cases tick with
    | test g =>
      rcases ih found with old | ⟨ref,d,hit,eq,save⟩
      · exact .inl old
      exact .inr ⟨ref,d,List.mem_cons_of_mem _ hit,eq,save⟩
    | call ref flag d =>
      rw [scan] at found
      rcases ih found with old | ⟨r,x,hit,eq,save⟩
      · cases flag
        · exact .inl old
        simp only [writeResult,ite_true,HayateRustOperands.record] at old
        split at old
        · rename_i cond
          obtain ⟨save,eq⟩ := Bool.and_eq_true_iff.mp cond
          exact .inr ⟨ref,d,List.mem_cons_self,(beq_iff_eq.mp eq).symm,save⟩
        exact .inl old
      exact .inr ⟨r,x,List.mem_cons_of_mem _ hit,eq,save⟩

end Fresh
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
