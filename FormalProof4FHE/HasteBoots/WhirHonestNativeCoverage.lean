module
public import FormalProof4FHE.HasteBoots.WhirHonestNativePreparation

@[expose] public section
/-! Concrete coverage of the selected stage sampler by the pre-wire query program. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeCoverage
open InputIndexedOracle NativeTranscript
open WhirHonestStreamDesign (Request)
open WhirHonestCompleteCollect (base)
open WhirHonestCompleteCoverage (covered)
open WhirHonestCompleteFinal (logOf)
open WhirHonestQueryInputs (fixed plans space)
open WhirHonestQuerySchedule (program)
open WhirHonestRecipeSelection (FirstOnly)
open WhirHonestFixedSampling (commands)
open WhirHonestNativeBounds (Shape work)
open WhirSharedMachine (shared history)
noncomputable section

variable (r : Request) (ok : r.table.ready = true)

abbrev replay := program (fixed (base r ok)) (plans (base r ok)) (space (base r ok))
  r.advice.aux r.layout r.fields

theorem cost (s : Shape r ok) :
    commands r.layout (fixed (base r ok)) ≤ 2^46 := by
  let c := WhirHonestCompleteSize.config r ok
  change WhirHonestJointHistory.limit c.fuel (WhirHonestFourRoots.budget r.layout)
    c.br c.ks c.rl c.rr ≤ 2^46
  have fuel : c.fuel = 9 := s.fuel
  have rl : c.rl ≤ 2^39 := s.rl
  have rr : c.rr ≤ 2^39 := s.rr
  unfold WhirHonestJointHistory.limit WhirHonestProducerCost.budget
  rw [fuel,s.mode,WhirHonestFourRoots.standalone]
  have := work c.br
  have := work c.ks
  omega

private theorem extend {A : Type} (p : OracleProgram.Program A) (w : World)
    (q : ℕ) (le : q ≤ 2^46) :
    (history OracleProgramMachine.step q p w).2.Sublist (logOf p w) := by
  unfold logOf history
  simp only [OracleProgramMachine.take_run,(WhirPrefixCongruence.prefix_data _ _ _).1]
  exact List.take_sublist_take_left le

set_option maxHeartbeats 1000000 in
theorem logged (s : Shape r ok) (w : World) :
    covered r ok w (logOf (replay r ok) w) := by
  have fst : FirstOnly r.layout := by rw [s.mode]; exact WhirHonestRecipeSelection.single
  have log := (WhirHonestQuerySampling.report (fixed (base r ok)) (plans (base r ok))
    (space (base r ok)) r.advice.aux r.layout r.fields w fst).2.2.2
  exact log.trans (extend (replay r ok) w _ (cost r ok s))

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeCoverage
