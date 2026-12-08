module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalReadOrigin
public import FormalProof4FHE.HasteBoots.NativeGoldBatchLifetimeSoundness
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

def externalProfile (w : World) : Digest :=
  fun i => ((run (setup ctx key decode) w).run.1.publicData[i.val]?).getD 0

abbrev batchAnchor (role : Fin 4) (profile : Digest) :=
  (PrivateCoinByteAnyProfile.withProfile (ClassicalGoldRoleBundle.target ctx.bundle role) profile).ctx

private def hazard {A : Type} (x : PrivateCoinExecutableSoundness.Target) (dummy profile : Digest)
    (p : (Program A ⊕ A) × List NativeTranscript.Observation) (w : World) : Prop :=
  let r := NativeBrakedownCalibration.radius .goldilocks x.role
  NativeGoldBatchFieldProximity.event dummy x.ctx x.primitive r profile OracleProgramMachine.step p w ∨
    NativeGoldBatchProfileColumnExposure.event dummy x.ctx x.primitive profile OracleProgramMachine.step p r w

private theorem hazard_origin (e : Tape × World) (horizon pos : ℕ) (role : Fin 4) (dummy : Digest)
    (bad : hazard (ClassicalGoldRoleBundle.target ctx.bundle role) dummy (externalProfile ctx key decode e.2)
      (runPrefix pos (prefixProgram ctx.bundle (setup ctx key decode) a e.1 horizon) e.2).run e.2) :
    ∃ n < horizon, ∃ k, batchAt ctx key decode a e n k role dummy := by
  let p := (runPrefix pos (prefixProgram ctx.bundle (setup ctx key decode) a e.1 horizon) e.2).run
  cases first : CausalStreamExposure.firstRead OracleProgramMachine.step p with
  | none =>
    change hazard _ _ _ p _ at bad
    simp [hazard,NativeGoldBatchFieldProximity.event,NativeGoldBatchFieldExposure.event,
      NativeGoldBatchProfileColumnExposure.event,NativeGoldBatchFieldExposure.select,NativeGoldBatchProfileColumnExposure.select,first] at bad
  | some input =>
    obtain ⟨n,early,k,log,read⟩ := first_read_origin ctx key decode a e horizon pos input first
    change (batchPacket ctx key decode a e n k).2 = p.2 at log
    refine ⟨n,early,k,?_⟩
    change hazard _ dummy (externalProfile ctx key decode e.2) (batchPacket ctx key decode a e n k) e.2
    change hazard _ _ _ p _ at bad
    simpa only [hazard,NativeGoldBatchFieldProximity.event,NativeGoldBatchFieldExposure.event,
      NativeGoldBatchProfileColumnExposure.event,NativeGoldBatchFieldExposure.select,NativeGoldBatchProfileColumnExposure.select,
      first,read,log] using bad

def earlyReceiptAt (e : Tape × World) (n k : ℕ) : Prop :=
  NativeEarlyReceiptBound.event (externalProfile ctx key decode e.2) OracleProgramMachine.step (batchPacket ctx key decode a e n k) e.2

private theorem receipt_origin (e : Tape × World) (horizon pos : ℕ)
    (bad : NativeEarlyReceiptBound.event (externalProfile ctx key decode e.2) OracleProgramMachine.step
      (runPrefix pos (prefixProgram ctx.bundle (setup ctx key decode) a e.1 horizon) e.2).run e.2) :
    ∃ n < horizon, ∃ k, earlyReceiptAt ctx key decode a e n k := by
  let p := (runPrefix pos (prefixProgram ctx.bundle (setup ctx key decode) a e.1 horizon) e.2).run
  obtain ⟨fuel,failed⟩ := bad
  change NativeEarlyReceiptBound.finiteEvent _ fuel _ p _ at failed
  cases first : CausalStreamExposure.firstRead OracleProgramMachine.step p with
  | none =>
    simp [NativeEarlyReceiptBound.finiteEvent,NativeFreshReceiptDigest.program,NativeEarlyReceiptPrefixRisk.select,
      first,run,NativeEarlyReceiptBound.matching] at failed
    exact False.elim failed
  | some input =>
    obtain ⟨n,early,k,log,read⟩ := first_read_origin ctx key decode a e horizon pos input first
    change (batchPacket ctx key decode a e n k).2 = p.2 at log
    refine ⟨n,early,k,fuel,?_⟩
    simpa only [NativeEarlyReceiptBound.finiteEvent,NativeFreshReceiptDigest.program,NativeEarlyReceiptPrefixRisk.select,
      first,read,log] using failed

/-- A wrong accepted native batch opening on the complete external history
forces a root disagreement, an early receipt, or a parsed field or column
hazard at an actual earlier caller or verifier primitive. -/
theorem primitive_batch_origin (e : Tape × World) (horizon depth : ℕ) (role : Fin 4) (dummy profile : Digest)
    (witness : NativeGoldBatchLifetimeSoundness.Witness M dummy (batchAnchor ctx role profile)
      (NativeBrakedownCalibration.radius .goldilocks (ClassicalGoldRoleBundle.target ctx.bundle role).role)
      e.2 (OracleProgram.runPrefix depth (prefixProgram ctx.bundle (setup ctx key decode) a e.1 horizon) e.2).run.2) :
    NativeRootFamilyLifetime.Bad dummy (history ctx.bundle (setup ctx key decode) a e horizon) ∨
    (∃ n < horizon, ∃ k, earlyReceiptAt ctx key decode a e n k) ∨
    (∃ n < horizon, ∃ k, batchAt ctx key decode a e n k role dummy) := by
  let x := ClassicalGoldRoleBundle.target ctx.bundle role
  let prog := prefixProgram ctx.bundle (setup ctx key decode) a e.1 horizon
  let past := SingleOpeningLifetimeSoundness.clean prog
  let r := NativeBrakedownCalibration.radius .goldilocks x.role
  have full : (CausalExposureLifetime.history past id OracleProgramMachine.step depth e.2).run.2 =
      (OracleProgram.runPrefix depth prog e.2).run.2 := congrArg Prod.snd (ProgramStreamReadCoverage.packet prog e.2 depth)
  have params : witness.candidate.parameters = x.ctx.parameters := witness.sameParameters
  have construction := x.constructed
  rw [←params] at construction
  have width : 3 ≤ witness.candidate.parameters.width.val := by
    rw [params,x.compatible.width]
    cases x.role <;> decide
  have covered := NativeGoldBatchCausalCoverage.accepted_coverage past (ObservationReplay.pure_replay prog) id
    OracleProgramMachine.step depth e.2 dummy witness.candidate witness.work x.tables x.message x.block x.blowup
    construction witness.primitive witness.choose witness.verifierFuel witness.memory witness.decoded witness.parsed
    witness.responseFits (full.symm ▸ witness.accepted) witness.capacity r width (full.symm ▸ witness.falseClaim)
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
    exact Or.inr (Or.inl (receipt_origin ctx key decode a e horizon pos ((ProfileMetadataErasure.receipt_event _ _ _ _ _).mp early)))
  · rw [ProgramStreamReadCoverage.packet] at field
    apply Or.inr ∘ Or.inr
    apply hazard_origin ctx key decode a e horizon pos role dummy
    apply Or.inl ∘ (ProfileMetadataErasure.field_event dummy x.ctx x.primitive r _ _ _ _ _).mp
    exact (NativeGoldBatchEventContext.field_event dummy _ _ params witness.primitive x.primitive r _ _ _ e.2).mp field
  · rw [ProgramStreamReadCoverage.packet] at column
    apply Or.inr ∘ Or.inr
    apply hazard_origin ctx key decode a e horizon pos role dummy
    apply Or.inr ∘ (ProfileMetadataErasure.profile_column_event dummy x.ctx x.primitive _ _ _ _ r _).mp
    exact (NativeGoldBatchEventContext.profile_column_event dummy _ _ params witness.primitive x.primitive r _ _ _ e.2).mp column

theorem wrong_batch_origin (e : Tape × World) (horizon : ℕ) (role : Fin 4) (dummy profile : Digest)
    (witness : NativeGoldBatchLifetimeSoundness.Witness M dummy (batchAnchor ctx role profile)
      (NativeBrakedownCalibration.radius .goldilocks (ClassicalGoldRoleBundle.target ctx.bundle role).role)
      e.2 (history ctx.bundle (setup ctx key decode) a e horizon)) :
    NativeRootFamilyLifetime.Bad dummy (history ctx.bundle (setup ctx key decode) a e horizon) ∨
    (∃ n < horizon, ∃ k, earlyReceiptAt ctx key decode a e n k) ∨
    (∃ n < horizon, ∃ k, batchAt ctx key decode a e n k role dummy) := by
  let prog := prefixProgram ctx.bundle (setup ctx key decode) a e.1 horizon
  apply primitive_batch_origin ctx key decode a e horizon (run prog e.2).run.2.length role dummy profile
  rw [show prefixProgram ctx.bundle (setup ctx key decode) a e.1 horizon = prog from rfl,ProgramObservationClock.complete_length]
  exact witness

def wrongBatch (dummy : Digest) (e : Tape × World) : Prop :=
  ∃ horizon role profile, Nonempty (NativeGoldBatchLifetimeSoundness.Witness M dummy (batchAnchor ctx role profile)
    (NativeBrakedownCalibration.radius .goldilocks (ClassicalGoldRoleBundle.target ctx.bundle role).role)
    e.2 (history ctx.bundle (setup ctx key decode) a e horizon))

/-- A native batch actually accepted on the service history has a claimed
row different from the fold of the public source table at that query. -/
def publicBatchError (dummy : Digest) (e : Tape × World) : Prop :=
  ∃ (horizon : ℕ) (stage : ClassicalGoldRoleBundle.Stage) (runtime : NativeGoldBatchPcsProgram.Context),
    ∃ work prepared, ∃ (choose : NativeGoldBatchPcsProgram.Scheduler M) (fuel : ℕ) (memory : M),
    (NativeGoldBatchResponseBinding.payload runtime.opening).length < TranscriptFrame.lengthLimit ∧
    NativeGoldBatchAnySourceRisk.Accepted e.2 (history ctx.bundle (setup ctx key decode) a e horizon)
      (ConstructedGoldNativeOpening.context ctx.bundle stage runtime) choose fuel memory work ∧
    ConstructedGoldNativeOpening.PublicWrong ctx.bundle stage runtime dummy e.2 work prepared
      (history ctx.bundle (setup ctx key decode) a e horizon)

theorem public_batch_covered (dummy : Digest) (e : Tape × World) (failed : publicBatchError ctx key decode a dummy e) :
    wrongBatch ctx key decode a dummy e := by
  obtain ⟨horizon,stage,runtime,work,prepared,choose,fuel,memory,fits,accepted,wrong⟩ := failed
  let candidate := ConstructedGoldNativeOpening.context ctx.bundle stage runtime
  obtain ⟨before,parent,valid,size⟩ := id accepted.1
  obtain ⟨digest,_,parsed,_,_⟩ := NativeGoldBatchPreparedChallenge.prepared_link candidate e.2 work
    prepared before parent valid size fits
  refine ⟨horizon,ClassicalGoldRoleBundle.roleIndex stage,runtime.parent.profile,⟨{
    candidate := candidate, sameParameters := rfl, sameProfile := rfl,
    primitive := (ConstructedGoldNativeOpening.origin ctx.bundle stage runtime).primitiveAt _ rfl,
    capacity := (ConstructedGoldNativeOpening.origin ctx.bundle stage runtime).capacityAt _ rfl,
    choose := choose, verifierFuel := fuel, memory := memory, work := work,
    decoded := _, parsed := parsed, responseFits := fits, accepted := accepted,
    falseClaim := ConstructedGoldNativeOpening.public_wrong_implies_falseClaim ctx.bundle stage runtime dummy
      e.2 work prepared accepted.1 fits _ parsed _ wrong }⟩⟩

def verifierBatchOverflow (dummy : Digest) (e : Tape × World) : Prop :=
  ∃ n k role, e ∈ sent ctx.bundle (setup ctx key decode) a n ∧
    batchQuota role * paidWork ctx key decode a n e ≤ batchCount ctx key decode a role e n k ∧
    batchAt ctx key decode a e n k role dummy

/-- Over the full interaction, the outstanding batch risk is confined to
root failures, early receipts, and failed reads beyond a service tick's
allowance. The causal assignment and the paid contribution are derived. -/
theorem root_or_wrong_batch_lifetime (coins : Measure Tape) (dummy : Digest) :
    let μ := coins.prod law
    let pre := setup ctx key decode
    μ {e | (∃ n, NativeRootFamilyLifetime.Bad dummy (history ctx.bundle pre a e n)) ∨ wrongBatch ctx key decode a dummy e} ≤
      (1/(2 : ENNReal)^132) * expectedServiceWork ctx.bundle pre a μ +
      μ ({e | ∃ n, NativeRootFamilyLifetime.Bad dummy (history ctx.bundle pre a e n)} ∪
        ({e | ∃ n k, earlyReceiptAt ctx key decode a e n k} ∪ {e | verifierBatchOverflow ctx key decode a dummy e})) := by
  intro μ pre
  let funded := ⋃ role, fundedBatchFailure ctx key decode a (batchQuota role) role dummy
  apply (measure_mono (t := funded ∪ _) ?_).trans
  · exact (measure_union_le _ _).trans (add_le_add (adaptive_batch_457 ctx key decode a coins dummy) le_rfl)
  · intro e h
    obtain root | ⟨horizon,role,profile,⟨witness⟩⟩ := h
    · exact Or.inr (Or.inl root)
    obtain root | ⟨n,_,k,early⟩ | ⟨n,_,k,bad⟩ := wrong_batch_origin ctx key decode a e horizon role dummy profile witness
    · exact Or.inr (Or.inl ⟨horizon,root⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨n,k,early⟩))
    · by_cases sentNow : e ∈ sent ctx.bundle pre a n
      · obtain paid | overflow := batch_failure_split ctx key decode a e n k role dummy bad
        · exact Or.inl (Set.mem_iUnion.mpr ⟨role,paid⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨n,k,role,sentNow,overflow,bad⟩))
      · exact Or.inl (Set.mem_iUnion.mpr ⟨role,caller_batch_funded ctx key decode a e n k role dummy sentNow bad⟩)

theorem wrong_batch_lifetime (coins : Measure Tape) (dummy : Digest) :
    let μ := coins.prod law
    let pre := setup ctx key decode
    μ {e | wrongBatch ctx key decode a dummy e} ≤
      (1/(2 : ENNReal)^132) * expectedServiceWork ctx.bundle pre a μ +
      μ ({e | ∃ n, NativeRootFamilyLifetime.Bad dummy (history ctx.bundle pre a e n)} ∪
        ({e | ∃ n k, earlyReceiptAt ctx key decode a e n k} ∪ {e | verifierBatchOverflow ctx key decode a dummy e})) := by
  exact (measure_mono (fun _ h => Or.inr h)).trans (root_or_wrong_batch_lifetime ctx key decode a coins dummy)

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
