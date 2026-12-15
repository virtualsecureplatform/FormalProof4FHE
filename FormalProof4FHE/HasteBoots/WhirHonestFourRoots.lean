module
public import FormalProof4FHE.HasteBoots.WhirHonestRootSelector

@[expose] public section
/-! Commit row zero, then compute the remaining three roots using the
rows selected by that digest. No hash cache or input separation is assumed. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestFourRoots
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open OracleProgram (Program run)
open WhirSharedMachine (shared)
open WhirHonestRootProgram (Computes)
open WhirHonestRootSelector.Row (cost selector exact_cost)
open WhirHonestLayout (Layout info)
open WhirHonestRound (commitments)
open WhirGroupSlots (Row Blocks)
noncomputable section

abbrev Roots := Row → Digest

def collect (first : Program Digest) (later : Digest → Row → Program Digest) :=
  OracleProgram.bind first fun a =>
  OracleProgram.bind (later a 1) fun b =>
  OracleProgram.bind (later a 2) fun c =>
  OracleProgram.bind (later a 3) fun d =>
  .pure (![a,b,c,d] : Roots)

def total (price : Row → ℕ) := price 0 + (price 1 + (price 2 + price 3))

private theorem collect_ok (first : Program Digest) (later : Digest → Row → Program Digest)
    (w : World) (v : Roots) (price : Row → ℕ)
    (start : Computes w first (v 0) (price 0))
    (rest : ∀ i, Computes w (later (v 0) i) (v i) (price i)) :
    (run (collect first later) (shared w)).run.1 = v ∧
    (run (collect first later) (shared w)).run.2.length = total price := by
  unfold collect total
  simp only [OracleProgram.run_bind,ObservationReplay.run_bind,start.1,start.2,
    (rest _).1,(rest _).2,List.length_append]
  constructor
  · funext i
    fin_cases i <;> rfl
  · rfl

variable (l : Layout) (ctx : Digest) (init : Blocks) (rows : Digest → Blocks)

def program := collect (selector l ctx init 0) (fun d => selector l ctx (rows d))

def budget := total (cost l)

theorem standalone : budget WhirHonestLayout.standalone = 262140 := by decide +kernel

theorem computed (w : World) (v : Roots)
    (first : v 0 = (commitments w ctx (info l w ctx init)).roots 0)
    (rest : v = (commitments w ctx (info l w ctx (rows (v 0)))).roots) :
    (run (program l ctx init rows) (shared w)).run.1 = v ∧
    (run (program l ctx init rows) (shared w)).run.2.length = budget l := by
  apply collect_ok
  · rw [first]
    exact exact_cost l ctx init 0 w
  · intro i
    have h := exact_cost l ctx (rows (v 0)) i w
    rw [← rest] at h
    exact h

end
end FormalProof4FHE.HasteBoots.WhirHonestFourRoots
