module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceRouter

@[expose] public section
/-! Isolate local comparisons, method returns and conditional markers in the projected Rust evaluator. -/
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

/-- A block contributes guard tests and at most one invocation,
including synthetic comparisons and returns. -/
def One (mark : D) (ticks : List (Tick D)) :=
  ticks = [] ∨ ∃ ref ok, ticks = [.call ref ok mark]

theorem oneLocal : One mark (localReports mark hook mem ss) := by
  unfold localReports
  split
  · exact .inl rfl
  rename_i stmt _
  cases stmt <;> first | exact .inl rfl | exact .inr ⟨_,_,rfl⟩

theorem oneOp : One mark (emitted mark i j term event) := by
  cases event with
  | some e =>
    rw [emitted,callReports]
    split
    · exact .inr ⟨_,_,rfl⟩
    exact .inl rfl
  | none =>
    cases term with
    | ret opt => cases opt <;> first | exact .inl rfl | exact .inr ⟨_,_,rfl⟩
    | _ => exact .inl rfl

theorem oneLast : One mark (closing mark mem term) := by
  cases term with
  | bool d u v hook =>
    rw [closing]
    split
    · cases hook <;> first | exact .inl rfl | exact .inr ⟨_,_,rfl⟩
    exact .inl rfl
  | _ => exact .inl rfl

theorem assigned_hook
    (seen : comparisonRef (some (assignment releaseLayout hook true src rhs)) = some ref) :
    hook = .comparison ref := by
  unfold assignment at seen
  split at seen
  · contradiction
  cases rhs with
  | use => dsimp only at seen; split at seen <;> contradiction
  | discriminant => dsimp only at seen; split at seen <;> contradiction
  | aggregate form _ =>
    cases form with
    | data _ alt =>
      cases alt with
      | none => contradiction
      | some => dsimp only at seen; split at seen <;> contradiction
    | _ => contradiction
  | binary op _ _ =>
    cases op <;> try contradiction
    cases hook <;> try contradiction
    cases seen
    rfl
  | _ => contradiction

theorem local_hook (visit : Tick.call ref flag data ∈ localReports mark hook mem ss) :
    hook = .comparison ref := by
  have e := generated visit
  cases hs : ss.getLast? with
  | none => rw [hs] at e; contradiction
  | some st =>
    rw [hs,Option.bind_some] at e
    cases st <;> try contradiction
    exact assigned_hook e

theorem ret_hook
    (visit : Tick.call ref flag data ∈ emitted mark i j (terminator releaseLayout hook exit) none) :
    hook = .result ref := by
  have e := on_return visit
  cases exit <;> try contradiction
  cases hook <;> try contradiction
  cases e
  rfl

theorem last_hook
    (visit : Tick.call ref flag data ∈ closing mark mem (terminator releaseLayout hook exit)) :
    hook = .trailer ref := by
  cases exit with
  | bool test y n =>
    cases hook <;> simp only [terminator,closing] at visit <;> split_ifs at visit <;>
      try contradiction
    simp only [markers,List.mem_singleton,Tick.call.injEq] at visit
    rw [visit.1]
  | _ => contradiction

end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
