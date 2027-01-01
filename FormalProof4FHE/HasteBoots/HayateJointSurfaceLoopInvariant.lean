module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLoopTargets

@[expose] public section
/-! Track completed rows and the exact checked prefix of the current row along Rust control-flow edges. -/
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

inductive Phase
  | row (next : Nat)
  | complete
  | away
  deriving DecidableEq

inductive Move
  | keep
  | test (col : Nat)
  | close
  deriving DecidableEq

/-- The source and destination are raw Rust block numbers. -/
structure Diagram where
  width : Nat
  once : Bool
  phase : Nat → Phase
  action : Nat → Nat → Move

structure Demand where
  total : Nat
  holds : Nat → Nat → Prop

variable {dgm : Diagram} {reqs : Demand} {step : Move} {phase phase' : Phase}

def done (dgm : Diagram) (reqs : Demand) (n : Nat) :=
  ∀ j < n, ∀ t < dgm.width, reqs.holds t j

def state (dgm : Diagram) (reqs : Demand) (n : Nat) : Phase → Prop
  | .row t => done dgm reqs n ∧ ∀ u < t, reqs.holds u n
  | .complete => done dgm reqs reqs.total
  | .away => True

def advance (dgm : Diagram) : Phase → Move → Phase
  | pre, .keep => pre
  | .row 0, .close => .complete
  | .row t, .test u =>
    if t = u then
      if t+1 = dgm.width then
        if dgm.once then .complete else .row 0
      else .row (t+1)
    else .away
  | _, _ => .away

def paid (dgm : Diagram) : Move → Nat
  | .test t => if t+1 = dgm.width then 1 else 0
  | _ => 0

def covers (reqs : Demand) (n : Nat) : Move → Prop
  | .test t => reqs.holds t n
  | .close => reqs.total ≤ n
  | .keep => True

theorem finish (le : reqs.total ≤ k) (completed : done dgm reqs k) :
    state dgm reqs n .complete :=
  fun j hj => completed j (hj.trans_le le)

theorem extend (completed : done dgm reqs n) (seen : ∀ u < i, reqs.holds u n)
    (next : reqs.holds i n) (endRow : i+1 = dgm.width) :
    done dgm reqs (n+1) := by
  intro j hj t ht
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with prior | rfl
  · exact completed j prior t ht
  rcases Nat.lt_or_eq_of_le (show t ≤ i by omega) with earlier | rfl
  · exact seen t earlier
  exact next

theorem move (single : dgm.once = true → reqs.total ≤ 1)
    (current : state dgm reqs n phase) (test : covers reqs n step) :
    state dgm reqs (n + paid dgm step) (advance dgm phase step) := by
  cases step with
  | keep => exact current
  | close =>
    cases phase with
    | row t =>
      cases t
      · exact finish test current.1
      exact True.intro
    | _ => exact True.intro
  | test t =>
    cases phase with
    | row u =>
      by_cases eq : u = t
      · subst u
        simp only [advance,paid,↓reduceIte]
        obtain ⟨prior,already⟩ := current
        split
        · rename_i last
          have all := extend prior already test last
          split
          · exact finish ((single (by assumption)).trans (by omega : 1 ≤ n+1)) all
          exact ⟨all,fun _ lt => False.elim (Nat.not_lt_zero _ lt)⟩
        refine ⟨prior,?_⟩
        intro j hj
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with earlier | rfl
        · exact already j earlier
        exact test
      simp only [advance,ite_eq_right eq]
      exact True.intro
    | _ => exact True.intro

/-- An edge may leave the part of the graph leading to the selected
append. Its destination then has no further obligations. -/
def edge (dgm : Diagram) (src dst : Nat) : Bool :=
  decide (dgm.phase dst = .away ∨
    dgm.phase dst = advance dgm (dgm.phase src) (dgm.action src dst))

theorem edge_sound (single : dgm.once = true → reqs.total ≤ 1)
    (current : state dgm reqs n (dgm.phase src))
    (ok : edge dgm src dst = true) (test : covers reqs n (dgm.action src dst)) :
    state dgm reqs (n + paid dgm (dgm.action src dst)) (dgm.phase dst) := by
  rcases of_decide_eq_true ok with miss | valid
  · rw [miss]; exact True.intro
  rw [valid]
  exact move single current test

end Loop
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
