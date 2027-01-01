module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLoopEdges

@[expose] public section
/-! Count successful full rows from the concrete prefix and force every comparison before the first required append. -/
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

def command (dgm : Diagram) (p : Passage S) : Move :=
  match p.next with
  | some next => dgm.action p.number next
  | none => .keep

def indexAt (dgm : Diagram) (ps : List (Passage S)) :=
  (ps.map fun p => paid dgm (command dgm p)).sum

theorem next_index (dgm : Diagram) (ps : List (Passage S)) (p : Passage S) :
    indexAt dgm (ps ++ [p]) = indexAt dgm ps + paid dgm (command dgm p) := by
  simp [indexAt]

def Local (dgm : Diagram) (reqs : Demand) (ps : List (Passage S)) :=
  ∀ before p after, ps = before ++ p :: after →
    covers reqs (indexAt dgm before) (command dgm p)

theorem progress {pre : List (Passage S)} (cert : legal dgm i target = true)
    (single : dgm.once = true → reqs.total ≤ 1) (top : i < count)
    (run : Execution h cleanup i post y pc mem x ps)
    (atPC : ∀ j, pc = some j → state dgm reqs (indexAt dgm pre) (dgm.phase j))
    (seen : Reached i target ps) (observed : Local dgm reqs (pre ++ ps)) :
    done dgm reqs reqs.total := by
  induction run generalizing pre with
  | done =>
    obtain ⟨_,mem,_⟩ := seen
    contradiction
  | @cons p ps valid rest ih =>
    have current := atPC _ rfl
    obtain ⟨q,mem,site,inside⟩ := seen
    rcases List.mem_cons.mp mem with rfl | later
    · rw [site,(checked cert).2.1] at current
      exact current
    have test := observed pre p ps rfl
    refine ih (pre := pre ++ [p]) ?_ ⟨q,later,site,inside⟩ ?_
    · intro j next
      rw [next_index,command,next]
      rw [command,next] at test
      exact edge_sound single current (follows cert valid top next) test
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using observed

theorem complete (cert : legal dgm i target = true)
    (single : dgm.once = true → reqs.total ≤ 1) (top : i < count)
    (run : Execution h cleanup i post y (some 0) mem x ps)
    (seen : Reached i target ps) (observed : Local dgm reqs ps) :
    done dgm reqs reqs.total := by
  refine progress (pre := []) cert single top run ?_ seen observed
  intro j eq
  cases eq
  rw [(checked cert).1]
  exact ⟨fun j hj => False.elim (Nat.not_lt_zero _ hj),
    fun _ h => False.elim (Nat.not_lt_zero _ h)⟩

theorem to_end (goal : Terminal i n target)
    (cert : legal dgm i target = true) (single : dgm.once = true → reqs.total ≤ 1)
    (ok : Ordered lib pick entry i a x y)
    (checks : ∀ fuel depth mem xs post ans ps,
      VisitedFrame lib pick entry fuel depth i x mem xs post ans y a ps →
      Local dgm reqs ps) :
    done dgm reqs reqs.total := by
  obtain ⟨_,_,_,_,_,_,_,v,visit⟩ := goal.touched ok
  exact complete cert single v.2.1.top v.2.2.2 visit (checks _ _ _ _ _ _ _ v)

end Loop
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
