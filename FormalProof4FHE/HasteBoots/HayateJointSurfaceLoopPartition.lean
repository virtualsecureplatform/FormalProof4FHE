module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLoopInduct

@[expose] public section
/-! Check explicit transfers and unchanged stretches of a loop as separate obligations. -/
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

namespace Wiring
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcEffects (base)
variable {a₀ a₁ : Addr} {keep : List Nat} {m₀ m₁ m₂ : Heap}

namespace Scratch
open HayateRustUllbc (Operand)
variable {ty : Nat}

inductive Zone
  | prior
  | explicitPC (j : Nat)
  | carry
  | pause
  | irrelevant
  deriving DecidableEq

structure Plan where
  zone : Nat → Zone
  edges : List (Nat × Nat)
  back : List Nat
  gap : List Nat
  kept : List Nat
  extra : List Nat

def permitted (i : Nat) (plan : Plan) (src dst : Nat) : Prop :=
  plan.zone dst = .irrelevant ∨ (src,dst) ∈ plan.edges ∨
    (cost i src dst = 0 ∧
      ((plan.zone src = .prior ∧ plan.zone dst = .prior) ∨
       (plan.zone src = .carry ∧ plan.zone dst = .carry ∧ src ∈ plan.back) ∨
       (plan.zone src = .pause ∧ plan.zone dst = .pause ∧ src ∈ plan.gap)))

instance (i : Nat) (plan : Plan) (src dst : Nat) : Decidable (permitted i plan src dst) := by
  unfold permitted
  infer_instance

def checkTo (i : Nat) (plan : Plan) (src : Nat) : Nat → Bool
  | 0 => true
  | dst+1 => decide (permitted i plan src dst)

def complete (i : Nat) (plan : Plan) :=
  (methods i).blocks.all fun b =>
    (outgoing (methods i) b).all (checkTo i plan b.number)

structure Rules where
  block : Nat → Fact
  carry : Fact
  pause : Fact

def obey (plan : Plan) (rules : Rules) (j : Nat) : Fact :=
  match plan.zone j with
  | .prior => fun n _ => n = 0
  | .explicitPC k => rules.block k
  | .carry => rules.carry
  | .pause => rules.pause
  | .irrelevant => fun _ _ => True

def StableAt (keep : List Nat) (goal : Fact) :=
  ∀ {n mem after}, goal n mem → Kept keep mem after → goal n after

variable {plan : Plan} {rules : Rules}

structure Closed (i : Nat) (ps : List (Passage S)) (plan : Plan) (rules : Rules) : Prop where
  origin : plan.zone 0 = .prior
  coverage : complete i plan = true
  back : plan.back.all (safeAt plan.kept i) = true
  gap : plan.gap.all (safeAt plan.extra i) = true
  carry : StableAt plan.kept rules.carry
  pause : StableAt plan.extra rules.pause
  links : ∀ e ∈ plan.edges, Along i ps (obey plan rules) e.1 e.2

theorem Closed.result (closed : Closed i ps plan rules)
    (path : Path i ps) (top : i < count) (seen : At i ps j n mem) :
    obey plan rules j n mem := by
  refine path.induct_at top ?_ ?_ seen
  · intro m
    simp only [obey,closed.origin]
  intro src dst b hb eq exit
  have all := closed.coverage
  simp only [complete,List.all_eq_true] at all
  have check := all _ hb _ exit
  rw [eq,checkTo] at check
  rcases of_decide_eq_true check with h | link | ⟨zero,normal⟩
  · intro _ _ _ _ _ _
    simp only [obey,h]
  · exact closed.links _ link
  intro n mem after seen hop state
  rw [zero,Nat.add_zero]
  rcases normal with ⟨s,t⟩ | ⟨s,t,k⟩ | ⟨s,t,k⟩
  · simpa only [obey,s,t] using state
  · simp only [obey,s,t] at state ⊢
    exact closed.carry state (hop.guarded closed.back k)
  simp only [obey,s,t] at state ⊢
  exact closed.pause state (hop.guarded closed.gap k)

end Scratch

end Wiring

end Loop
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
