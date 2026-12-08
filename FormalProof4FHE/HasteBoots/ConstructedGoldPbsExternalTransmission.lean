module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalFirst
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ClassicalGoldRoleBundle (Bundle)
open InputIndexedOracle (World law)
open PrivateCoinReplay (Tape)
open PrivateCoinByteMachine (State)
open OracleProgram (Program run)
open MeasureTheory
noncomputable section

def transmission (a : Machine) (s : State) := if calls a s then 1 + (s.machine.tapes 0).length else 0

theorem transmission_add_le (bundle : Bundle) {M : Type} (d : Deployment M) (a : Machine)
    (e : Tape × World) (s : State) :
    s.work + transmission a s ≤ (advance bundle d a e s).work := by
  unfold advance transmission
  split
  · exact le_rfl
  · rw [PrivateCoinByteMachine.tick_work_eq,Nat.add_zero]
    omega

variable {M : Type} (bundle : Bundle) (setup : Program (Deployment M)) (a : Machine)
def requestCost (n : ℕ) (e : Tape × World) : ENNReal :=
  transmission a (state bundle (run setup e.2).run.1 a e n)

theorem measurable_requestCost (n : ℕ) : Measurable (requestCost bundle setup a n) := by
  have h := PrivateCoinScores.score_measurable (fun t => OracleProgram.run_replay (prefixProgram bundle setup a t n))
    (prefix_finite bundle setup a n) (fun r => (transmission a r.1.2 : ENNReal))
  unfold requestCost
  simpa only [prefix_value] using h

theorem total_transmission_le (μ : Measure (Tape × World)) :
    ∑' n, (∫⁻ e, requestCost bundle setup a n e ∂μ) ≤ expectedServiceWork bundle setup a μ := by
  rw [←lintegral_tsum (fun n => (measurable_requestCost bundle setup a n).aemeasurable)]
  apply lintegral_mono
  intro e
  change (∑' i, requestCost bundle setup a i e) ≤ _
  rw [ENNReal.tsum_eq_iSup_nat]
  apply iSup_le
  intro n
  let d := (run setup e.2).run.1
  have total (k : ℕ) : ∑ i ∈ Finset.range k, transmission a (state bundle d a e i) ≤ (state bundle d a e k).work := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      exact (Nat.add_le_add_right ih _).trans (transmission_add_le bundle d a e _)
  exact le_trans (by unfold requestCost; exact_mod_cast total n)
    (le_iSup (fun k => ((state bundle d a e k).work : ENNReal)) n)

/-- Charge a first uncovered success to any earlier tick, including an
ordinary attacker tick only if separately paid. Here the budget counts only
service transmission and includes the full request length. -/
theorem first_uncovered_of_transmission (comparison : ConstructedGoldPbsMachineHistory.Adversary M)
    (events : ℕ → Set (Tape × World))
    (cover : {e | firstUncovered bundle setup a comparison e} ⊆ ⋃ n, events n)
    (paid : ∀ n, (2 : ENNReal)^128 * (comparison.coins.prod law) (events n) ≤
      (553/1024 : ENNReal) * ∫⁻ e, requestCost bundle setup a n e ∂(comparison.coins.prod law)) :
    (2 : ENNReal)^128 * (comparison.coins.prod law) {e | firstUncovered bundle setup a comparison e} ≤
      (553/1024 : ENNReal) * expectedServiceWork bundle setup a (comparison.coins.prod law) := by
  apply (mul_le_mul_of_nonneg_left ((measure_mono cover).trans (measure_iUnion_le _)) (by positivity)).trans
  rw [←ENNReal.tsum_mul_left]
  apply (ENNReal.tsum_le_tsum paid).trans
  rw [ENNReal.tsum_mul_left]
  exact mul_le_mul' le_rfl (total_transmission_le bundle setup a _)

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
