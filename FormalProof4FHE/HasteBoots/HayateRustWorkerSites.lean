module
public import FormalProof4FHE.HasteBoots.HayateRustSource.Blocks
public import FormalProof4FHE.HasteBoots.HayateRustRounds

@[expose] public section
/-!
# Parallel call sites in the release verifier and the lifted single-round branch
-/
namespace FormalProof4FHE.HasteBoots.HayateRustWorkerSites

open HayateRustFlow HayateRustCalls HayateRustSource
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α D : Type} {i : Nat} {a : Call α} {r : Local α} {m : Model α}
    {es : List (Event D)} {e : Event D}
/-- In the lifted verifier the final table group loop and its
    callback are reachable only on the single-round branch. -/
def permit (l : Nat) : Bool := l != 29 && l != 40

def reachable : Nat :=
  0x6bd7fffffffffff8000000101010102040810208300820820ccc30a30842118a99bb6c935fff6bffb335ffffdbffef77ffffffdbff6bfffeedfffffd35fffffffffff4b

set_option maxHeartbeats 65000000 in
private theorem checked :
    confines (narrow liftChecks.code liftChecks.guards liftChecks.later) permit reachable = true :=
  by decide +kernel

theorem multiple (rounds : (((a.arg 0).get 3).get 2).len ≠ 1)
    (run : Accepts ((library liftChecks.id).active m a r) es) (here : e ∈ es) :
    e.letter ≠ 29 ∧ e.letter ≠ 40 := by
  have subset : Accepts (narrow liftChecks.code liftChecks.guards liftChecks.later) es :=
    accepts_narrow (f := fun g => g.admits (eval m a r g.expr).tag)
      (fun g _ h => HayateRustRounds.final_lift r rounds g h) run
  simpa only [permit,Bool.and_eq_true,bne_iff_ne] using confined checked subset e here

/-- Exhaust the actual parallel instructions, including the two
    alternate monomorphizations outside the prepared verifier. -/
def classified (i : Nat) : HayateRustMir.Instruction → Bool
  | .invoke ref _ _ (some cb) => decide (i = tablePaths.id ∧ ref.letter = 1 ∧ cb.letter = 3 ∨
      i = liftChecks.id ∧ ref.letter = 29 ∧ cb.letter = 40 ∨
      i = liftChecksOutsideFold.id ∨ i = helper70.id)
  | _ => true

set_option maxHeartbeats 145000000 in
set_option maxRecDepth 65000 in
private theorem complete : (List.range 183).all (fun i =>
    (methods i).blocks.all fun b => b.instructions.all (classified i)) = true := by
  decide +kernel

theorem sites {bb : HayateRustMir.Block} {ref cb : HayateRustMir.SiteRef}
    {d : Nat} {how : HayateRustMir.Poll} (top : i < 183) (hit : bb ∈ (methods i).blocks)
    (op : .invoke ref d how (some cb) ∈ bb.instructions) :
    i = tablePaths.id ∧ ref.letter = 1 ∧ cb.letter = 3 ∨
      i = liftChecks.id ∧ ref.letter = 29 ∧ cb.letter = 40 ∨
      i = liftChecksOutsideFold.id ∨ i = helper70.id := by
  have all := List.all_eq_true.mp complete _ (List.mem_range.mpr top)
  have valid := List.all_eq_true.mp all _ hit
  exact of_decide_eq_true (List.all_eq_true.mp valid _ op)
end
end FormalProof4FHE.HasteBoots.HayateRustWorkerSites
