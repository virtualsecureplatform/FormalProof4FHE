module
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePassage

@[expose] public section
/-! Relate finite ordinary runs to their unique source paths in both directions. The bound counts exactly one step per normal block, including a returning block. -/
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

inductive Execution (h : Handler S) (cleanup : Dispose) (i : Nat) (post : Heap) (y : S) :
    Option Nat → Heap → S → List (Passage S) → Prop
  | done : Execution h cleanup i post y none post y []
  | cons {p : Passage S} {ps : List (Passage S)}
      (valid : p.Valid h cleanup i)
      (tail : Execution h cleanup i post y p.next p.after p.stop ps) :
      Execution h cleanup i post y (some p.number) p.mem p.start (p :: ps)

theorem recorded (ok : run h cleanup i fuel pc mem x = some (post,y)) :
    ∃ ps, Execution h cleanup i post y pc mem x ps ∧ ps.length ≤ fuel := by
  induction fuel generalizing pc mem x with
  | zero =>
    cases pc with
    | none => cases ok;exact ⟨_,.done,le_rfl⟩
    | some => contradiction
  | succ fuel ih =>
    cases pc with
    | none => cases ok;exact ⟨_,.done,Nat.zero_le _⟩
    | some j =>
      obtain ⟨raw,next,after,z,hit,block,tail⟩ := ran ok
      obtain ⟨p,entry,rfl,rfl,rfl,rfl,rfl,rfl⟩ := Passage.recover hit block
      obtain ⟨ps,rest,bound⟩ := ih tail
      exact ⟨_,.cons entry rest,Nat.succ_le_succ bound⟩

theorem Execution.checked (ok : Execution h cleanup i post y pc mem x ps)
    (bound : ps.length ≤ fuel) :
    run h cleanup i fuel pc mem x = some (post,y) := by
  induction ok generalizing fuel with
  | done => cases fuel <;> rfl
  | cons valid rest ih =>
    cases fuel with
    | zero => exact False.elim (Nat.not_succ_le_zero _ bound)
    | succ fuel =>
      simpa only [run,valid.hit,Option.bind_eq_bind,Option.bind_some,valid.executed]
        using ih (Nat.le_of_succ_le_succ bound)

theorem run_iff :
    run h cleanup i fuel pc mem x = some (post,y) ↔
      ∃ ps, Execution h cleanup i post y pc mem x ps ∧ ps.length ≤ fuel :=
  ⟨recorded,fun ⟨_,exec,n⟩ => exec.checked n⟩

theorem Execution.unique {other : Heap}
    (one : Execution h cleanup i post y pc mem x ps)
    (two : Execution h cleanup i other z pc mem x qs) :
    post = other ∧ y = z ∧ ps = qs := by
  induction one generalizing qs with
  | done =>
    cases two
    exact ⟨rfl,rfl,rfl⟩
  | @cons p ps valid rest ih =>
    generalize eq : p.number = j at two
    generalize memEq : p.mem = before at two
    generalize startEq : p.start = state at two
    cases two with
    | @cons p' qs valid' rest' =>
      have same := valid.unique valid' eq memEq startEq
      subst p'
      obtain ⟨out,final,rfl⟩ := ih rest'
      exact ⟨out,final,rfl⟩

theorem Execution.end_state (ok : Execution h cleanup i post y pc mem x ps)
    (last : pc = none) : post = mem ∧ y = x ∧ ps = [] := by
  cases last
  cases ok
  exact ⟨rfl,rfl,rfl⟩

theorem long_enough (ok : run h cleanup i fuel pc mem x = some (post,y))
    (le : fuel ≤ gas) : run h cleanup i gas pc mem x = some (post,y) := by
  obtain ⟨_,exec,n⟩ := recorded ok
  exact exec.checked (n.trans le)

theorem Frame.trace (frame : Frame lib fuel depth i x mem xs post ans y) :
    ∃ ps, Execution (handler lib fuel depth) lib.cleanup i post y
      (some 0) (enter i mem xs) x ps ∧ ps.length ≤ fuel :=
  recorded frame.ran

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
