module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcExit

@[expose] public section
/-!
# Align Rust memory operations with instruction offsets and two-phase calls
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPhases

open HayateRustUllbc HayateRustUllbcHeap HayateRustSource
open HayateRustUllbcProjection (callee statements terminator)
open HayateRustUllbcSchedule (schedule Group clear perform)
open HayateRustMir (Callee Statement Instruction)
open HayateRustWordFlow (calls)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {i k : Nat} {bb : BasicBlock} {inv : Invocation} {ds : List Nat}
/-- An observed visit or an unwrap check precedes the destination
    write. Argument moves and the call itself belong only to the
    last phase. An observed return has no assignment. -/
inductive Action
  | localStep (st : Step)
  | inspect (inv : Invocation)
  | invoke (inv : Invocation)
  | emit

structure Phase where
  dead : List Nat
  action : Action

def localStep (g : Group) : Phase := ⟨g.dead,.localStep g.instr⟩

def invocation (ds : List Nat) (inv : Invocation) : Callee → List Phase
  | .visit _ | .unwrap _ => [⟨ds,.inspect inv⟩,⟨[],.invoke inv⟩]
  | _ => [⟨ds,.invoke inv⟩]

def ending (i : Nat) (bb : BasicBlock) (ds : List Nat) : List Phase :=
  let label := siteHooks i bb.number
  match bb.exit with
  | .call inv .. => invocation ds inv (callee releaseLayout label inv)
  | .ret => match label with
    | .result _ => [⟨ds,.emit⟩]
    | _ => []
  | _ => []

def phases (i : Nat) (bb : BasicBlock) : List Phase :=
  let plan := schedule bb.body
  plan.groups.map localStep ++ ending i bb plan.finalDead

def instructions (i : Nat) (bb : BasicBlock) : List Instruction :=
  let label := siteHooks i bb.number
  (statements releaseLayout label bb.body).map Statement.interpret ++
    calls (terminator releaseLayout label bb.exit)
theorem invocation_length (ds : List Nat) (inv : Invocation) (f : Callee) (d : Nat) :
    (invocation ds inv f).length = (f.interpret d).length := by cases f <;> rfl

theorem ending_length (i : Nat) (bb : BasicBlock) (ds : List Nat) :
    (ending i bb ds).length =
      (calls (terminator releaseLayout (siteHooks i bb.number) bb.exit)).length := by
  unfold ending
  cases e : bb.exit with
  | call inv _ _ => exact invocation_length _ _ _ _
  | ret => cases siteHooks i bb.number <;> rfl
  | _ => rfl

theorem count_eq (i : Nat) (bb : BasicBlock) :
    (phases i bb).length = (instructions i bb).length := by
  have localLength := congrArg List.length
    (HayateRustUllbcOperations.slots releaseLayout (siteHooks i bb.number) bb.body)
  rw [List.length_map,List.length_map] at localLength
  simp only [phases,instructions,List.length_append,List.length_map,
    HayateRustUllbcSchedule.length,ending_length,localLength]
def callsLast : List Phase → Prop
  | [] => True
  | p :: ps => (∀ inv, p.action = .invoke inv → ps = []) ∧ callsLast ps

theorem ready (i : Nat) (bb : BasicBlock) : callsLast (phases i bb) := by
  have last (ds : List Nat) : callsLast (ending i bb ds) := by
    unfold ending
    dsimp only
    cases bb.exit with
    | call inv _ _ =>
      have ok (f : Callee) : callsLast (invocation ds inv f) := by
        cases f <;> simp [invocation,callsLast]
      exact ok _
    | ret => cases siteHooks i bb.number <;> simp [callsLast]
    | _ => trivial
  unfold phases
  dsimp only
  generalize (schedule bb.body).groups = gs
  induction gs with
  | nil => exact last _
  | cons g gs ih =>
    exact ⟨fun _ h => (by cases h),ih⟩
def invoked (p : Phase) : Option Invocation :=
  match p.action with
  | .invoke f => some f
  | _ => none

theorem unique (i : Nat) (bb : BasicBlock) :
    (phases i bb).filterMap invoked =
      (match bb.exit with | .call inv .. => [inv] | _ => []) := by
  have empty (gs : List Group) : (gs.map localStep).filterMap invoked = [] := by
    induction gs with
    | nil => rfl
    | cons _ _ ih => exact ih
  simp only [phases,List.filterMap_append,empty,List.nil_append,ending]
  cases bb.exit with
  | call inv _ _ =>
    have one (ds : List Nat) (f : Callee) :
        (invocation ds inv f).filterMap invoked = [inv] := by cases f <;> rfl
    exact one _ _
  | ret => cases siteHooks i bb.number <;> rfl
  | _ => rfl
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPhases
