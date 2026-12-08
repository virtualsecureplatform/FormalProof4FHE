module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalBatchLifetime
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ConstructedGoldClassicalStandardEntry (Context)
open ConstructedGoldPbsExternalSetup (Key Packet setup)
open NativeRootMessage (Digest)
open InputIndexedOracle (Input World law)
open PrivateCoinReplay (Tape)
open OracleProgram (run)
open MeasureTheory
open scoped Classical
noncomputable section

variable {M : Type} (ctx : Context M) (key : Key) (decode : Input → Option (Packet M)) (a : Machine)

/-- The two native parsers decide eligibility before the oracle responds. -/
def batchEligible (role : Fin 4) (p : ExternalPacket) : Prop :=
  (NativeGoldBatchFieldExposure.select OracleProgramMachine.step p).isSome ∨
    (NativeGoldBatchProfileColumnExposure.select (ClassicalGoldRoleBundle.target ctx.bundle role).ctx
      OracleProgramMachine.step p).isSome

abbrev batchPacket (e : Tape × World) (n k : ℕ) :=
  (primitivePrefix ctx.bundle (setup ctx key decode) a e.1 n k e.2).run

theorem batchAt_eligible (e : Tape × World) (n k : ℕ) (role : Fin 4) (dummy : Digest)
    (h : batchAt ctx key decode a e n k role dummy) :
    batchEligible ctx role (batchPacket ctx key decode a e n k) := by
  obtain h | h := h
  · left
    unfold NativeGoldBatchFieldProximity.event NativeGoldBatchFieldExposure.event at h
    split at h
    next => contradiction
    next eqn => simp [batchPacket,eqn]
  · right
    unfold NativeGoldBatchProfileColumnExposure.event at h
    split at h
    next => contradiction
    next eqn => simp [batchPacket,eqn]

/-- A later packet determines every earlier packet in the same tick,
including the state of the continuation at that depth. -/
theorem batchPacket_earlier (t : Tape) (n i k : ℕ) (le : i ≤ k) (w other : World)
    (same : batchPacket ctx key decode a (t,other) n k = batchPacket ctx key decode a (t,w) n k) :
    batchPacket ctx key decode a (t,other) n i = batchPacket ctx key decode a (t,w) n i := by
  let pre := setup ctx key decode
  have truth := (primitive_replay ctx.bundle pre a t n k).truthful other
  change ∀ obs ∈ (batchPacket ctx key decode a (t,other) n k).2, _ at truth
  rw [same] at truth
  apply (primitive_replay ctx.bundle pre a t n i).replay w other
  intro obs member
  apply truth
  simp only [batchPacket,primitivePrefix,ObservationReplay.run_bind,List.mem_append] at member ⊢
  apply member.imp id
  have pref := OracleMachine.log_prefix OracleProgramMachine.step i k le
    (advanceProgram ctx.bundle (run (prefixProgram ctx.bundle pre a t n) w).run.1.1 a t
      (run (prefixProgram ctx.bundle pre a t n) w).run.1.2) w
  simp only [OracleProgramMachine.take_run] at pref
  exact fun h => pref.subset h

/-- Count eligible reads strictly before the current primitive. Rejected
requests and attacker queries use exactly the same rule. -/
def batchCount (role : Fin 4) (e : Tape × World) (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => batchCount role e n k + if batchEligible ctx role (batchPacket ctx key decode a e n k) then 1 else 0

theorem batchCount_fixed (role : Fin 4) (t : Tape) (n k : ℕ) (w other : World)
    (same : batchPacket ctx key decode a (t,other) n k = batchPacket ctx key decode a (t,w) n k) :
    batchCount ctx key decode a role (t,other) n k = batchCount ctx key decode a role (t,w) n k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have old := batchPacket_earlier ctx key decode a t n k (k+1) (by omega) w other same
    simp only [batchCount,ih old,old]

theorem measurable_batchCount (role : Fin 4) (n k : ℕ) :
    Measurable (fun e => batchCount ctx key decode a role e n k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    apply ih.add
    apply Measurable.ite _ measurable_const measurable_const
    exact PrivateCoinScores.event_measurable
      (fun t => primitive_replay ctx.bundle (setup ctx key decode) a t n k)
      (primitive_finite ctx.bundle (setup ctx key decode) a n k) (batchEligible ctx role)

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
