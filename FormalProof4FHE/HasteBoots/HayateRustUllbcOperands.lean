module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcLiveSlots

@[expose] public section
/-!
# Obtain live words and monitored operands from the active Rust frame
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcOperands

open HayateRustUllbc HayateRustUllbcHeap HayateRustUllbcPhases
open HayateRustUllbcDestinations (direct)
open HayateRustUllbcBlock (tick beforeExit)
open HayateRustUllbcSchedule (clear)
open HayateRustUllbcMove (take)
open HayateRustUllbcCall (Service Request prepare)
open HayateRustUllbcEval (tagOrBits)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {i k d n : Nat} {bb : BasicBlock} {inv : Invocation}
    {p : Phase} {lib : Service} {mem out : Heap}
/-- The value observed by a live local write is the value in memory
    after executing that same write. There is no default for a vacant
    slot, a missing return, an invalid move or an untyped destination. -/
def scalar (lib : Service) (mem : Heap) (p : Phase) : Option Nat := do
  let d ← direct p
  let after ← tick lib mem p
  tagOrBits (after (.localSlot d))

theorem measured (dst : direct p = some d) (ok : tick lib mem p = some out) :
    scalar lib mem p = tagOrBits (out (.localSlot d)) := by
  rw [scalar,dst,ok]
  rfl

theorem source (got : scalar lib mem p = some n) :
    ∃ d after, direct p = some d ∧ tick lib mem p = some after ∧
      tagOrBits (after (.localSlot d)) = some n := by
  rw [scalar] at got
  obtain ⟨d,dst,run⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨after,exec,read⟩ := Option.bind_eq_some_iff.mp run
  exact ⟨d,after,dst,exec,read⟩

/-- Monitored operations receive an evaluated call, the two actual
    comparison inputs, a return place or the trailer condition. -/
inductive Operands
  | call (req : Request)
  | compare (left right : Nat)
  | result (v : Datum)
  | trailer (bit : Nat)
def atAction (mem : Heap) : Action → Option (Operands × Heap)
  | .invoke inv | .inspect inv => do
    let (req,after) ← prepare mem inv
    return (.call req,after)
  | .localStep (.assign _ (.binary .ne x y)) => do
    let (a,next) ← take mem x
    let (b,after) ← take next y
    return (.compare (← a.bits?) (← b.bits?),after)
  | .localStep _ => none
  | .emit => do return (.result (← (mem (.localSlot 0)).present),mem)

def atExit (mem : Heap) : End → Option (Operands × Heap)
  | .bool test .. => do
    let (bit,after) ← HayateRustUllbcExit.readBits mem test
    return (.trailer bit,after)
  | _ => none

/-- Looking at the operands makes no change to the current frame.
    The returned snapshot is for marshalling references only. -/
def arguments (i : Nat) (bb : BasicBlock) (k : Nat) (mem : Heap) : Option (Operands × Heap) :=
  let ps := phases i bb
  match ps[k]? with
  | some p => atAction (clear mem p.dead) p.action
  | none =>
    if k = ps.length then atExit (beforeExit i bb mem) bb.exit
    else none
theorem request {req : Request} (hit : (phases i bb)[k]? = some p)
    (site : p.action = .inspect inv ∨ p.action = .invoke inv)
    (ok : arguments i bb k mem = some (.call req,out)) :
    req.invocation = inv ∧ req.values.length = inv.args.length ∧
      prepare (clear mem p.dead) inv = some (req,out) := by
  simp only [arguments,hit] at ok
  have got : prepare (clear mem p.dead) inv = some (req,out) := by
    rcases site with eq | eq <;> rw [eq,atAction] at ok
    all_goals
      obtain ⟨⟨v,after⟩,read,done⟩ := Option.bind_eq_some_iff.mp ok
      cases done
      exact read
  have valid := HayateRustUllbcCall.prepared got
  exact ⟨valid.1,valid.2.1,got⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcOperands
