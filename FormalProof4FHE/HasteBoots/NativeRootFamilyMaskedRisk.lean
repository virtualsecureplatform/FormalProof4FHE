module

public import FormalProof4FHE.HasteBoots.NativeRootFamilyHashStep
public import FormalProof4FHE.HasteBoots.ReferenceMaskedEvents

@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeRootFamilyMaskedRisk

open InputIndexedOracle (Input World law)
open NativeRootMessage (Digest)
open NativeTranscript (Observation Execution)
open NativeMerkleShapeFamily (shape)
open NativeRootFamilyHashStep (event_for risk_for conditional_bound_for checkpointState first_unsafe_for risk_for_le_log)
open MeasureTheory ProbabilityTheory
open scoped Classical

noncomputable section

variable {Payload : Type} (enc : MerkleOracle.Encoding Input Digest Payload)

/-- Per-request envelope on a prefix whose entry and byte counts are below the cutoff. -/
def cutoffRate (cutoff : ℕ) : ENNReal :=
  ((3 * cutoff + 256 * cutoff * cutoff : ℕ) : ENNReal) / (2 : ENNReal)^512

def packetEvent {A : Type} (dummy : Digest)
    (packet : (OracleProgram.Program A ⊕ A) × List Observation) (world : World) : Prop :=
  match OracleProgram.nextRequest packet.1 with
  | some (.hash input) => event_for enc dummy input packet.2 world
  | _ => False

def packetRisk {A : Type} (dummy : Digest)
    (packet : (OracleProgram.Program A ⊕ A) × List Observation) : ENNReal :=
  match OracleProgram.nextRequest packet.1 with
  | some (.hash input) => risk_for enc dummy input packet.2
  | _ => 0

theorem packet_conditional {A : Type}
    {past : World → Execution (OracleProgram.Program A ⊕ A)} (replay : ObservationReplay.Replayable past)
    (dummy : Digest) (world : World) :
    (law[|{other | (past other).run = (past world).run}])
      {other | packetEvent enc dummy (past other).run other} ≤ packetRisk enc dummy (past world).run := by
  have fixed : (law[|{other | (past other).run = (past world).run}])
      {other | packetEvent enc dummy (past other).run other} =
      (law[|{other | (past other).run = (past world).run}])
      {other | packetEvent enc dummy (past world).run other} := by
    apply NativeShakeProjection.conditional_event_congr replay world
    intro other same
    rw [same]
  rw [fixed]
  cases chosen : OracleProgram.nextRequest (past world).run.1 with
  | none => simp only [packetEvent, packetRisk, chosen, Set.ofPred_false, measure_empty, le_refl]
  | some request =>
    cases request with
    | start => simp only [packetEvent, packetRisk, chosen, Set.ofPred_false, measure_empty, le_refl]
    | read => simp only [packetEvent, packetRisk, chosen, Set.ofPred_false, measure_empty, le_refl]
    | hash input =>
      simpa only [packetEvent, packetRisk, chosen] using conditional_bound_for enc replay dummy world input

def maskedRisk {A : Type} (dummy : Digest) (cutoff : ℕ)
    (packet : (OracleProgram.Program A ⊕ A) × List Observation) : ENNReal :=
  if ReferenceMaskedEvents.small cutoff packet then packetRisk enc dummy packet else 0

def MaskedFailure {A : Type} (program : OracleProgram.Program A) (dummy : Digest) (cutoff : ℕ) (world : World) : Prop :=
  ∃ position, ReferenceMaskedEvents.small cutoff (OracleProgram.runPrefix position program world).run ∧
    packetEvent enc dummy (OracleProgram.runPrefix position program world).run world

theorem maskedFailure_of_small {A : Type} (program : OracleProgram.Program A) (dummy : Digest) (cutoff : ℕ) (world : World)
    (small : ∀ position, ReferenceMaskedEvents.small cutoff (OracleProgram.runPrefix position program world).run)
    (notSafe : ¬CheckpointCollision.Safe enc dummy shape (checkpointState enc dummy (OracleProgram.run program world).run.2)) :
    MaskedFailure enc program dummy cutoff world := by
  obtain ⟨position, input, requested, failed⟩ := first_unsafe_for enc program dummy world notSafe
  exact ⟨position, small position, by simpa only [packetEvent, requested] using failed⟩

def maskedCharge {A : Type} (program : OracleProgram.Program A) (dummy : Digest) (cutoff : ℕ) (world : World) : ENNReal :=
  ∑' position : ℕ, maskedRisk enc dummy cutoff (OracleProgram.runPrefix position program world).run

theorem maskedFailure_le_charge {A : Type} (program : OracleProgram.Program A) (dummy : Digest) (cutoff : ℕ) :
    law {world | MaskedFailure enc program dummy cutoff world} ≤
      ∫⁻ world, maskedCharge enc program dummy cutoff world ∂law := by
  have union : {world | MaskedFailure enc program dummy cutoff world} =
      ⋃ position : ℕ, {world | ReferenceMaskedEvents.small cutoff (OracleProgram.runPrefix position program world).run ∧
        packetEvent enc dummy (OracleProgram.runPrefix position program world).run world} := by
    ext world
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, MaskedFailure]
  rw [union]
  calc
    _ ≤ ∑' position : ℕ, law {world |
        ReferenceMaskedEvents.small cutoff (OracleProgram.runPrefix position program world).run ∧
        packetEvent enc dummy (OracleProgram.runPrefix position program world).run world} :=
      measure_iUnion_le _
    _ ≤ ∑' position : ℕ, ∫⁻ world,
        maskedRisk enc dummy cutoff (OracleProgram.runPrefix position program world).run ∂law :=
      ENNReal.tsum_le_tsum (fun position =>
        MaskedOracleBound.bound (OracleProgram.prefix_replay position program) id
          (ReferenceMaskedEvents.small cutoff)
          {world | packetEvent enc dummy (OracleProgram.runPrefix position program world).run world}
          (packetRisk enc dummy) (packet_conditional enc (OracleProgram.prefix_replay position program) dummy))
    _ = _ := (lintegral_tsum (fun position => (OracleExecutionLaw.score_measurable
      (OracleProgram.prefix_replay position program) (maskedRisk enc dummy cutoff)).aemeasurable)).symm

theorem maskedCharge_le_log {A : Type} (program : OracleProgram.Program A) (dummy : Digest) (cutoff : ℕ)
    (world : World) :
    maskedCharge enc program dummy cutoff world ≤ (OracleProgram.run program world).run.2.length * cutoffRate cutoff := by
  apply ProgramObservationClock.score_sum
  · intro packet
    unfold maskedRisk
    split
    next small =>
      unfold packetRisk
      split
      next input _ =>
        refine (risk_for_le_log enc dummy input packet.2).trans ?_
        unfold cutoffRate
        apply ENNReal.div_le_div_right
        apply Nat.cast_le.mpr
        exact Nat.add_le_add (Nat.mul_le_mul_left 3 small.1.le)
          (Nat.mul_le_mul (Nat.mul_le_mul_left 256 small.2.le) small.2.le)
      all_goals exact zero_le
    next => exact zero_le
  · intro packet absent
    have request : CausalSeedExposure.request OracleProgramMachine.step packet.1 =
        OracleProgram.nextRequest packet.1 := by
      cases packet.1 with
      | inr => rfl
      | inl p => cases p <;> rfl
    simp only [maskedRisk, packetRisk, ← request, absent, ite_self]


end
end FormalProof4FHE.HasteBoots.NativeRootFamilyMaskedRisk
