module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLoopResult

@[expose] public section
/-! Locate the exact preceding Rust block at a join with one incoming edge. -/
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

variable {pre rest : List (Passage S)} {q : Passage S}

theorem at_tail (run : Execution h cleanup i post y pc mem x ps)
    (eq : ps = pre ++ p :: rest) :
    p.Valid h cleanup i ∧ Execution h cleanup i post y p.next p.after p.stop rest := by
  induction pre generalizing ps pc mem x with
  | nil =>
    subst ps
    cases run with
    | cons pass next => exact ⟨pass,next⟩
  | cons q pre ih =>
    subst ps
    cases run with
    | cons _ tail => exact ih tail rfl

theorem begins (run : Execution h cleanup i post y pc mem x (p :: rest)) :
    pc = some p.number ∧ mem = p.mem ∧ x = p.start := by
  cases run
  exact ⟨rfl,rfl,rfl⟩

/-- Every visit away from entry has a predecessor in the same execution.
The predecessor's exit heap and state are the actual inputs to the visit. -/
theorem previous (run : Execution h cleanup i post y (some 0) mem x ps)
    (eq : ps = pre ++ p :: rest) (nz : p.number ≠ 0) :
    ∃ init q, pre = init ++ [q] ∧ q.Valid h cleanup i ∧
      q.next = some p.number ∧ q.after = p.mem ∧ q.stop = p.start := by
  rcases List.eq_nil_or_concat' pre with rfl | ⟨init,q,rfl⟩
  · subst ps
    exact False.elim (nz (Option.some.inj (begins run).1.symm))
  rw [List.append_assoc] at eq
  obtain ⟨valid,tail⟩ := at_tail (pre := init) run eq
  exact ⟨init,q,rfl,valid,begins tail⟩

abbrev Incoming := Nat → Option Nat

def originates (back : Incoming) (src : Nat) : Nat → Bool
  | 0 => true
  | dst+1 =>
    match back dst with
    | some n => n == src
    | none => true

def uniqueFrom (i : Nat) (back : Incoming) :=
  (methods i).blocks.all fun b =>
    (outgoing (methods i) b).all (originates back b.number)

variable {back : Incoming}

theorem uniqueFrom_source (cert : uniqueFrom i back = true)
    (valid : q.Valid h cleanup i) (top : i < count)
    (exit : q.next = some dst) (found : back dst = some src) :
    q.number = src := by
  have moves := outgoing_step valid top (by rw [exit];simp)
  have num := (MachineCode.number valid.hit).symm.trans valid.aligned.number
  rw [exit] at moves
  simp only [uniqueFrom,List.all_eq_true] at cert
  have fromPC := cert _ (List.mem_of_find?_eq_some valid.project) _ moves
  rw [num]
  exact (beq_iff_eq.mp (by simpa only [nextPC,originates,found] using fromPC :
    (src == q.code.number) = true)).symm

theorem earlier (cert : uniqueFrom i back = true)
    (site : back dst = some src) (nz : dst ≠ 0)
    (cost : paid dgm (dgm.action src dst) = 0)
    (run : Execution h cleanup i post y (some 0) mem x ps) (top : i < count)
    (eq : ps = pre ++ p :: rest) (pos : p.number = dst) :
    ∃ init q, ps = init ++ q :: p :: rest ∧ q.Valid h cleanup i ∧
      q.number = src ∧ q.after = p.mem ∧ indexAt dgm pre = indexAt dgm init := by
  subst dst
  obtain ⟨init,q,rfl,ok,step,after,_⟩ := previous run eq nz
  have loc := uniqueFrom_source cert ok top step site
  refine ⟨init,q,?_,ok,loc,after,?_⟩
  · rw [List.append_assoc] at eq
    exact eq
  rw [next_index,command,step,loc]
  exact congrArg (indexAt dgm init + ·) cost

end Loop
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
