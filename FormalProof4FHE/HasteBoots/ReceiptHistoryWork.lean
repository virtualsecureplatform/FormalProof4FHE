module
public import FormalProof4FHE.HasteBoots.ProgramReceiptCollision
public import FormalProof4FHE.HasteBoots.ProgramObservationClock
@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeFinalReconstructionBudget
open InputIndexedOracle (World)
open OracleProgram (Program run runPrefix)
noncomputable section

/-- The receipt charges on a complete run count at most one fresh trial
per observation, against only the target bytes and keys already present. -/
theorem receipt_charges_le_history {A : Type} (program : Program A) (world : World) :
    let history := (run program world).run.2
    ProgramReceiptCoverage.totalCharge program world + ProgramReceiptCollision.totalCharge program world ≤
      (history.length : ENNReal) *
        (((ReceiptDigestTargets.inputBytes history : ENNReal) + history.length) / 2^512) := by
  intro history
  have prefixLog (position : ℕ) : (runPrefix position program world).run.2.IsPrefix history := by
    simpa only [history, OracleProgramMachine.take_run] using
      OracleProgramMachine.log_prefix_run position program world
  have bytes (position : ℕ) :
      ReceiptDigestTargets.inputBytes (runPrefix position program world).run.2 ≤ ReceiptDigestTargets.inputBytes history := by
    obtain ⟨tail, same⟩ := prefixLog position
    rw [← same]
    simp only [ReceiptDigestTargets.inputBytes, List.map_append, List.sum_append]
    exact Nat.le_add_right _ _
  have bound (score : (Program A ⊕ A) × List NativeTranscript.Observation → ENNReal) (cap : ENNReal)
      (bounded : ∀ position, score (runPrefix position program world).run ≤ cap)
      (absent : ∀ position, (run program world).run.2.length ≤ position →
        score (runPrefix position program world).run = 0) :
      (∑' position : ℕ, score (runPrefix position program world).run) ≤ (history.length : ENNReal) * cap := by
    rw [tsum_eq_sum (s := Finset.range history.length) (fun position outside =>
      absent position (Nat.le_of_not_gt (by simpa only [Finset.mem_range] using outside)))]
    exact (Finset.sum_le_sum (fun position _ => bounded position)).trans (by simp [nsmul_eq_mul])
  have coverage := bound (FreshReceiptTargetRisk.risk OracleProgramMachine.step)
    ((ReceiptDigestTargets.inputBytes history : ENNReal) / 2^512) (by
      intro position
      unfold FreshReceiptTargetRisk.risk
      split
      · exact zero_le
      · exact ENNReal.div_le_div_right (Nat.cast_le.mpr
          ((ReceiptDigestTargets.card _).trans (bytes position))) _) (by
      intro position outside
      have noRequest := ProgramObservationClock.request_after_length program world position outside
      simp [FreshReceiptTargetRisk.risk, FreshReceiptTargetRisk.select, CausalStreamExposure.firstRead, noRequest])
  have collision := bound (ReceiptCollisionRisk.risk OracleProgramMachine.step)
    ((history.length : ENNReal) / 2^512) (by
      intro position
      unfold ReceiptCollisionRisk.risk
      split
      · exact zero_le
      · exact ENNReal.div_le_div_right (Nat.cast_le.mpr
          ((ReceiptPayloadView.card _).trans (prefixLog position).length_le)) _) (by
      intro position outside
      have noRequest := ProgramObservationClock.request_after_length program world position outside
      simp [ReceiptCollisionRisk.risk, ReceiptCollisionRisk.select, noRequest])
  rw [ENNReal.add_div, mul_add]
  exact add_le_add coverage collision

/-- A cap on the total named input bytes and observations gives a linear
receipt charge in the actual observation count. -/
theorem receipt_charges_le_of_history_cap {A : Type} (program : Program A) (world : World)
    (cap : ℕ) (bounded : let history := (run program world).run.2
      ReceiptDigestTargets.inputBytes history + history.length ≤ cap) :
    ProgramReceiptCoverage.totalCharge program world + ProgramReceiptCollision.totalCharge program world ≤
      ((run program world).run.2.length : ENNReal) * ((cap : ENNReal) / 2^512) := by
  apply (receipt_charges_le_history program world).trans
  apply mul_le_mul' le_rfl
  apply ENNReal.div_le_div_right
  exact_mod_cast bounded

theorem receipt_named_bytes_le_input_work (history : List NativeTranscript.Observation) :
    ReceiptDigestTargets.inputBytes history ≤ ClosedByteMachineRootBudget.inputWork history := by
  induction history with
  | nil => exact le_rfl
  | cons entry rest ih =>
    simp only [ReceiptDigestTargets.inputBytes, ClosedByteMachineRootBudget.inputWork, List.map_cons, List.sum_cons] at *
    apply Nat.add_le_add ?_ ih
    cases entry with
    | start => exact Nat.zero_le _
    | output input offset raw =>
      simp only [ReceiptDigestTargets.namedBytes, NativeParentLedgerPools.inputOf]
      split <;> simp
    | hash => exact le_rfl

end
end FormalProof4FHE.HasteBoots.NativeFinalReconstructionBudget
