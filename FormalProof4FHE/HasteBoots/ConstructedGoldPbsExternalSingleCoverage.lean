module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalBatchCharges
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ConstructedGoldClassicalStandardEntry (Context)
open ConstructedGoldPbsExternalSetup (Key Packet setup)
open NativeRootMessage (Digest)
open InputIndexedOracle (Input World law)
open PrivateCoinReplay (Tape)
open OracleProgram (Program run runPrefix)
open MeasureTheory
noncomputable section

variable {M : Type} (ctx : Context M) (key : Key) (decode : Input → Option (Packet M)) (a : Machine)

/-- Representative retaining the parameters of the selected single-opening role. -/
def singleTarget (role : Fin 4) : NativeGoldPcsExecution.Context :=
  {ConstructedGoldPbsOpeningWork.target ctx.bundle with parameters := (ClassicalGoldRoleBundle.entry ctx.bundle role).initialized.parameters}

def singleOrigin (role : Fin 4) : CacheBackedSingleOpening.Origin (singleTarget ctx role) :=
  AllocatedSingleOpeningOrigin.ofEntry (ClassicalGoldRoleBundle.entry ctx.bundle role)
    (ClassicalGoldRoleBundle.entry_good ctx.bundle role) _ rfl

abbrev singleRole (role : Fin 4) := (ClassicalGoldRoleBundle.target ctx.bundle role).role

theorem single_matches (role : Fin 4) : SingleOpeningCalibration.Matches (singleTarget ctx role) (singleRole ctx role) :=
  let c := (ClassicalGoldRoleBundle.target ctx.bundle role).compatible
  ⟨c.width,c.height,c.message,c.queries⟩

def singleHazard {A : Type} (role : Fin 4) (dummy : Digest)
    (p : (Program A ⊕ A) × List NativeTranscript.Observation) (w : World) : Prop :=
  let r := NativeBrakedownCalibration.radius .goldilocks (singleRole ctx role)
  let target := singleTarget ctx role
  let root := (singleOrigin ctx role).primitive
  SingleOpeningFieldProximity.event dummy target root r target.transcript.profile OracleProgramMachine.step p w ∨
    SingleOpeningProfileColumnExposure.event dummy target root target.transcript.profile OracleProgramMachine.step p r w

abbrev singleAt (e : Tape × World) (n k : ℕ) (role : Fin 4) (dummy : Digest) :=
  singleHazard ctx role dummy (batchPacket ctx key decode a e n k) e.2

private theorem single_origin (e : Tape × World) (horizon pos : ℕ) (role : Fin 4) (dummy : Digest)
    (bad : singleHazard ctx role dummy
      (runPrefix pos (prefixProgram ctx.bundle (setup ctx key decode) a e.1 horizon) e.2).run e.2) :
    ∃ n < horizon, ∃ k, singleAt ctx key decode a e n k role dummy := by
  let p := (runPrefix pos (prefixProgram ctx.bundle (setup ctx key decode) a e.1 horizon) e.2).run
  cases first : CausalStreamExposure.firstRead OracleProgramMachine.step p with
  | none =>
    change singleHazard ctx role dummy p _ at bad
    simp [singleHazard,SingleOpeningFieldProximity.event,SingleOpeningFieldExposure.event,
      SingleOpeningProfileColumnExposure.event,SingleOpeningFieldExposure.select,SingleOpeningProfileColumnExposure.select,first] at bad
  | some input =>
    obtain ⟨n,early,k,log,read⟩ := first_read_origin ctx key decode a e horizon pos input first
    change (batchPacket ctx key decode a e n k).2 = p.2 at log
    refine ⟨n,early,k,?_⟩
    change singleHazard ctx role dummy (batchPacket ctx key decode a e n k) e.2
    change singleHazard ctx role dummy p _ at bad
    simpa only [singleHazard,SingleOpeningFieldProximity.event,SingleOpeningFieldExposure.event,
      SingleOpeningProfileColumnExposure.event,SingleOpeningFieldExposure.select,SingleOpeningProfileColumnExposure.select,
      first,read,log] using bad

def singleEarlyAt (e : Tape × World) (n k : ℕ) : Prop :=
  SingleOpeningEarlyReceiptBound.event (fun _ => 0) OracleProgramMachine.step (batchPacket ctx key decode a e n k) e.2

private theorem single_receipt_origin (e : Tape × World) (horizon pos : ℕ)
    (bad : SingleOpeningEarlyReceiptBound.event (fun _ => 0) OracleProgramMachine.step
      (runPrefix pos (prefixProgram ctx.bundle (setup ctx key decode) a e.1 horizon) e.2).run e.2) :
    ∃ n < horizon, ∃ k, singleEarlyAt ctx key decode a e n k := by
  let p := (runPrefix pos (prefixProgram ctx.bundle (setup ctx key decode) a e.1 horizon) e.2).run
  obtain ⟨fuel,failed⟩ := bad
  change SingleOpeningEarlyReceiptBound.finiteEvent _ fuel _ p _ at failed
  cases first : CausalStreamExposure.firstRead OracleProgramMachine.step p with
  | none =>
    simp [SingleOpeningEarlyReceiptBound.finiteEvent,SingleOpeningFreshReceiptDigest.program,SingleOpeningEarlyReceiptPrefixRisk.select,
      first,run,SingleOpeningEarlyReceiptBound.matching] at failed
    exact False.elim failed
  | some input =>
    obtain ⟨n,early,k,log,read⟩ := first_read_origin ctx key decode a e horizon pos input first
    change (batchPacket ctx key decode a e n k).2 = p.2 at log
    refine ⟨n,early,k,fuel,?_⟩
    simpa only [SingleOpeningEarlyReceiptBound.finiteEvent,SingleOpeningFreshReceiptDigest.program,SingleOpeningEarlyReceiptPrefixRisk.select,
      first,read,log] using failed

/-- A wrong accepted native single opening on the complete external history
forces a root disagreement, an early receipt, or a parsed field or column
hazard at an actual earlier caller or verifier primitive. -/
theorem primitive_single_origin (e : Tape × World) (horizon depth : ℕ) (role : Fin 4) (dummy profile : Digest)
    (witness : SingleOpeningLifetimeSoundness.Witness M dummy (OriginalHelperAnyProfile.retarget (singleTarget ctx role) profile)
      (NativeBrakedownCalibration.radius .goldilocks (ClassicalGoldRoleBundle.target ctx.bundle role).role)
      e.2 (OracleProgram.runPrefix depth (prefixProgram ctx.bundle (setup ctx key decode) a e.1 horizon) e.2).run.2) :
    NativeRootFamilyLifetime.Bad dummy (history ctx.bundle (setup ctx key decode) a e horizon) ∨
    (∃ n < horizon, ∃ k, singleEarlyAt ctx key decode a e n k) ∨
    (∃ n < horizon, ∃ k, singleAt ctx key decode a e n k role dummy) := by
  let target := singleTarget ctx role
  let root := (singleOrigin ctx role).primitive
  let prog := prefixProgram ctx.bundle (setup ctx key decode) a e.1 horizon
  let past := SingleOpeningLifetimeSoundness.clean prog
  let r := NativeBrakedownCalibration.radius .goldilocks (singleRole ctx role)
  have full : (CausalExposureLifetime.history past id OracleProgramMachine.step depth e.2).run.2 =
      (OracleProgram.runPrefix depth prog e.2).run.2 := congrArg Prod.snd (ProgramStreamReadCoverage.packet prog e.2 depth)
  have params : witness.candidate.parameters = target.parameters := witness.sameParameters
  have width : 3 ≤ witness.candidate.parameters.width.val := by
    rw [params,(single_matches ctx role).width]
    cases singleRole ctx role <;> decide
  have covered := SingleOpeningCausalCoverage.accepted_coverage past (ObservationReplay.pure_replay prog) id
    OracleProgramMachine.step depth e.2 dummy witness.receipt witness.origin witness.choose witness.verifierFuel
    witness.memory witness.decoded witness.parsed witness.responseFits (full.symm ▸ witness.accepted) r width
    (full.symm ▸ witness.falseClaim)
  rcases covered with old | old | disagree | ⟨pos,_,early⟩ | ⟨pos,_,field⟩ | ⟨pos,_,column⟩
  · cases old
  · cases old
  · rw [full] at disagree
    have audit := NativeRootFamilyAudit.disagreement_implies_bad dummy e.2 _ ((OracleProgram.prefix_replay depth prog).truthful e.2)
    have decisions : (fun first second : Digest => Fintype.decidablePiFintype first second) =
        NativeGoldColumnAuthentication.digestDecidableEq := Subsingleton.elim _ _
    rw [decisions] at audit
    have growing := OracleProgramMachine.log_prefix_run depth prog e.2
    rw [OracleProgramMachine.take_run] at growing
    exact Or.inl (NativeRootFamilyAudit.bad_persistent dummy e.2 _ _ ((OracleProgram.run_replay prog).truthful e.2) growing (audit disagree))
  · rw [ProgramStreamReadCoverage.packet] at early
    exact Or.inr (Or.inl (single_receipt_origin ctx key decode a e horizon pos ((SingleOpeningProfileErasure.receipt_event _ _ _ _ _).mp early)))
  · rw [ProgramStreamReadCoverage.packet] at field
    apply Or.inr ∘ Or.inr
    apply single_origin ctx key decode a e horizon pos role dummy
    apply Or.inl ∘ (SingleOpeningProfileErasure.field_event dummy target root r _ _ _ _ _).mp
    exact (SingleOpeningEventContext.field_event dummy _ _ params witness.origin.primitive root r _ _ _ e.2).mp field
  · rw [ProgramStreamReadCoverage.packet] at column
    apply Or.inr ∘ Or.inr
    apply single_origin ctx key decode a e horizon pos role dummy
    apply Or.inr ∘ (SingleOpeningProfileErasure.profile_column_event dummy target root _ _ _ _ r _).mp
    exact (SingleOpeningEventContext.profile_column_event dummy _ _ params witness.origin.primitive root r _ _ _ e.2).mp column

theorem wrong_single_origin (e : Tape × World) (horizon : ℕ) (role : Fin 4) (dummy profile : Digest)
    (witness : SingleOpeningLifetimeSoundness.Witness M dummy (OriginalHelperAnyProfile.retarget (singleTarget ctx role) profile)
      (NativeBrakedownCalibration.radius .goldilocks (ClassicalGoldRoleBundle.target ctx.bundle role).role)
      e.2 (history ctx.bundle (setup ctx key decode) a e horizon)) :
    NativeRootFamilyLifetime.Bad dummy (history ctx.bundle (setup ctx key decode) a e horizon) ∨
    (∃ n < horizon, ∃ k, singleEarlyAt ctx key decode a e n k) ∨
    (∃ n < horizon, ∃ k, singleAt ctx key decode a e n k role dummy) := by
  let prog := prefixProgram ctx.bundle (setup ctx key decode) a e.1 horizon
  apply primitive_single_origin ctx key decode a e horizon (run prog e.2).run.2.length role dummy profile
  rw [show prefixProgram ctx.bundle (setup ctx key decode) a e.1 horizon = prog from rfl,ProgramObservationClock.complete_length]
  exact witness

def wrongSingle (dummy : Digest) (e : Tape × World) : Prop :=
  ∃ horizon role profile, Nonempty (SingleOpeningLifetimeSoundness.Witness M dummy (OriginalHelperAnyProfile.retarget (singleTarget ctx role) profile)
    (NativeBrakedownCalibration.radius .goldilocks (ClassicalGoldRoleBundle.target ctx.bundle role).role)
    e.2 (history ctx.bundle (setup ctx key decode) a e horizon))

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
