module
public import FormalProof4FHE.HasteBoots.HayateRustReturnValues

@[expose] public section
/-!
# Private receiver positions in the monomorphized Rust call sites
-/
namespace FormalProof4FHE.HasteBoots.HayateRustPrivacy

open HayateRustMir HayateRustCalls HayateRustLocals HayateRustAssignments
open HayateRustSource HayateRustCells HayateRustFrozen HayateRustInstructions
open HayateRustSwitches HayateRustProjectTags HayateRustOutcomes
open HayateRustJumps HayateRustRun HayateRustOperands
open HayateRustAvailable (Log)
open HayateRustMachinePath
open HayateRustIsolation HayateRustReturnValues
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α S : Type} {a c : Call α} {i n k : Nat}
    {r : Register} {bank : Bank α} {model : Model α}
    {op : Instruction} {ret : Value α} {ref : SiteRef}
def slots : Instruction → List SiteRef
  | .invoke ref _ _ worker => ref :: worker.toList
  | .visit ref => [ref]
  | _ => []

def places (bb : Block) : List SiteRef :=
  bb.instructions.flatMap slots ++ match bb.endOp with
    | .bool _ _ _ (some ref) => [ref]
    | _ => []

def reserved : Target → Bool
  | .body j => j == variablePoint.id || j == quadraticSteps.id
  | .foreign _ => false

def free : List Term → Bool
  | [] | .opaque :: _ => true
  | _ => false

def checked (m : Method) (p : HayateRustAssignments.Program) :=
  m.blocks.all fun bb => (places bb).all fun ref =>
    !reserved (m.sites ref.letter).target || free (p.operands ref.point)

def aligned (i : Nat) := checked (methods i) (HayateRustSource.registers i)

set_option maxHeartbeats 54000000 in
set_option maxRecDepth 58000 in
private theorem finite : (List.range 183).all aligned = true := by decide +kernel

theorem all (i : Nat) : aligned i = true := by
  by_cases h : i < 183
  · exact List.all_eq_true.mp finite _ (List.mem_range.mpr h)
  obtain ⟨n,rfl⟩ : ∃ n, i = n + 183 := ⟨i - 183,by omega⟩
  exact List.all_eq_true.mp finite 0 (by simp)

theorem clear {bb : Block} (block : bb ∈ (methods i).blocks) (used : ref ∈ places bb)
    (secret : privateInput (target i ref)) :
    firstFree (source model i a bank ref) = true := by
  have start := List.all_eq_true.mp (List.all_eq_true.mp (all i) bb block) ref used
  have yes : reserved (target i ref) = true := by
    generalize target i ref = t at *
    cases t with
    | foreign => cases secret
    | body j => rcases secret with rfl|rfl <;> rfl
  change (!reserved (target i ref) || _) = true at start
  simp only [yes,Bool.not_true,Bool.false_or] at start
  unfold source readArgs
  cases e : (HayateRustSource.registers i).operands ref.point with
  | nil => rfl
  | cons x xs => rw [e] at start; cases x <;> first | rfl | cases start
end
end FormalProof4FHE.HasteBoots.HayateRustPrivacy
