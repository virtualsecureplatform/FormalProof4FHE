module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalTraceAgreement
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open InputIndexedOracle (Input World)
open OracleProgram (Program run runPrefix)
noncomputable section

namespace LookupTrace
variable {A B : Type} {program : Program A} {target : Program B} {world : World} {position : ℕ}

def first {input : Input} (original : ProgramFirstStreamRead.First program world input)
    (logs : (run program world).run.2 = (run target world).run.2) : ProgramFirstStreamRead.First target world input :=
  let moved := (trace_first_at logs original).choose
  let eqn := (trace_first_at logs original).choose_spec
  { moved with position := original.position
               active := eqn ▸ moved.active
               history := eqn ▸ moved.history
               fresh := eqn ▸ moved.fresh
               outputAt := eqn ▸ moved.outputAt }

namespace Scalar

def parent (original : OriginalParentFamily.Family program position world) (logs : (run program world).run.2 = (run target world).run.2)
    (same : (runPrefix position target world).run.2 = (runPrefix position program world).run.2) :
    OriginalParentFamily.Family target position world where
  registry := original.registry
  helper := original.helper
  requests := original.requests
  input := original.input
  parent := original.parent
  bindings := original.bindings
  known := by rw [same]; exact original.known
  parsed := original.parsed
  bindingParsed := original.bindingParsed
  computed := original.computed
  requests_eq := original.requests_eq
  related := original.related
  nonempty := original.nonempty
  helperFull := logs ▸ original.helperFull
  registryFull := fun slot => logs ▸ original.registryFull slot

def family (original : OriginalScalarFamily.Family program position world) (logs : (run program world).run.2 = (run target world).run.2)
    (same : (runPrefix position target world).run.2 = (runPrefix position program world).run.2) :
    OriginalScalarFamily.Family target position world :=
  ⟨parent original.parent logs same,original.input,original.roots,original.parsed,original.quote⟩

def selection (original : AllocatedJobFamily.Selection program position world) (logs : (run program world).run.2 = (run target world).run.2)
    (same : (runPrefix position target world).run.2 = (runPrefix position program world).run.2) :
    AllocatedJobFamily.Selection target position world :=
  ⟨original.ctx,original.body,original.allocation,original.origin,original.index,original.job,original.geometry,
    family original.family logs same,original.registry,original.helper,original.requests,original.roots⟩

theorem observed (sample : LookupFactorFixation.Sample) (logs : (run program world).run.2 = (run target world).run.2)
    (sampleWorld : sample.view.reader.world = world)
    (original : ProgramFactorFixation.Observed program sample) : ProgramFactorFixation.Observed target sample := by
  unfold ProgramFactorFixation.Observed at original ⊢
  rw [sampleWorld] at original ⊢
  rw [←logs]
  exact original

def candidate (original : JobReferenceCandidate.Candidate program position world) (logs : (run program world).run.2 = (run target world).run.2) :
    JobReferenceCandidate.Candidate target position world := by
  have same := (trace_prefix_agrees logs position).symm
  exact {
    selection := selection original.selection logs same
    first := first original.first logs
    first_position := original.first_position
    compression := ⟨original.compression.value,original.compression.world_eq,original.compression.input_eq,
      original.compression.position_eq,observed _ logs original.compression.world_eq original.compression.observed⟩
    offset := ⟨original.offset.value,original.offset.world_eq,original.offset.input_eq,
      original.offset.position_eq,observed _ logs original.offset.world_eq original.offset.observed⟩
    point := ⟨original.point.value,original.point.world_eq,original.point.input_eq,
      original.point.position_eq,observed _ logs original.point.world_eq original.point.observed⟩
    roots_fit := original.roots_fit
    reader_statement := original.reader_statement
    reader_transcript := original.reader_transcript
    compression_native := original.compression_native
    offset_native := original.offset_native
    point_native := original.point_native }

def packet {input : Input} {ordinal : ℕ} (original : AttainableIdentityEvent.Packet program position input ordinal world)
    (logs : (run program world).run.2 = (run target world).run.2) : AttainableIdentityEvent.Packet target position input ordinal world :=
  ⟨⟨candidate original.classed.val logs,original.classed.property⟩,original.message,original.messageAt,
    original.configuration,original.found⟩

end Scalar

namespace ScalarSum
open Scalar (candidate)

theorem test (original : JobReferenceCandidate.Candidate program position world) (logs : (run program world).run.2 = (run target world).run.2)
    (dummy : NativeRootMessage.Digest) (message : NativeScalarBatchWire.Message) :
    CanonicalSumCandidate.test (candidate original logs) dummy message = CanonicalSumCandidate.test original dummy message := by
  have same := (trace_prefix_agrees logs position).symm
  unfold CanonicalSumCandidate.test CanonicalSumCandidate.tables CanonicalCandidateFixation.helpers
  simp only [same]
  rfl

def packet {input : Input} {ordinal : ℕ} (original : CanonicalSumAttainableEvent.Packet program position input ordinal world)
    (logs : (run program world).run.2 = (run target world).run.2) : CanonicalSumAttainableEvent.Packet target position input ordinal world :=
  ⟨⟨candidate original.classed.val logs,original.classed.property⟩,original.message,original.messageAt,
    original.configuration,original.found⟩

theorem event {input : Input} {ordinal : ℕ} (logs : (run program world).run.2 = (run target world).run.2)
    (dummy : NativeRootMessage.Digest)
    (original : CanonicalSumAttainableEvent.Event program position input ordinal dummy world) :
    CanonicalSumAttainableEvent.Event target position input ordinal dummy world := by
  obtain ⟨witness,occurred⟩ := original
  refine ⟨packet witness logs,?_⟩
  change ScalarRecoveredUnboundedLaw.event _ _ _ (CanonicalSumCandidate.test (candidate witness.classed.val logs) dummy witness.message) world
  rw [test]
  exact occurred

theorem lifetime_event (logs : (run program world).run.2 = (run target world).run.2) (dummy : NativeRootMessage.Digest)
    (original : CanonicalSumLifetime.Event program dummy world) :
    CanonicalSumLifetime.Event target dummy world := by
  obtain ⟨position,input,ordinal,occurred⟩ := original
  exact ⟨position,input,ordinal,event logs dummy occurred⟩

end ScalarSum

namespace ScalarIdentity
open Scalar (candidate packet)

theorem test (original : JobReferenceCandidate.Candidate program position world) (logs : (run program world).run.2 = (run target world).run.2)
    (dummy : NativeRootMessage.Digest) (message : NativeScalarBatchWire.Message) :
    CanonicalCandidateTest.test (candidate original logs) dummy message = CanonicalCandidateTest.test original dummy message := by
  have same := (trace_prefix_agrees logs position).symm
  change (if (CanonicalCandidateScalarTest.info original).maxMultiplicands.val = 3 then _ else _) = _
  unfold CanonicalCandidateTest.test CanonicalCandidateScalarTest.fullTest CanonicalCandidateScalarTest.partialTest
    CanonicalCandidateTables.fullTables CanonicalCandidateTables.partialTables
    CanonicalCandidateFixation.sources CanonicalCandidateFixation.helpers
  simp only [same]
  rfl

theorem event {input : Input} {ordinal : ℕ} (logs : (run program world).run.2 = (run target world).run.2)
    (dummy : NativeRootMessage.Digest)
    (original : CanonicalAttainableEvent.Event program position input ordinal dummy world) :
    CanonicalAttainableEvent.Event target position input ordinal dummy world := by
  obtain ⟨witness,occurred⟩ := original
  refine ⟨packet witness logs,?_⟩
  change ScalarRecoveredUnboundedLaw.event _ _ _ (CanonicalCandidateTest.test (candidate witness.classed.val logs) dummy witness.message) world
  rw [test]
  exact occurred

theorem lifetime_event (logs : (run program world).run.2 = (run target world).run.2) (dummy : NativeRootMessage.Digest)
    (original : CanonicalScalarLifetime.Event program dummy world) :
    CanonicalScalarLifetime.Event target dummy world := by
  obtain ⟨position,input,ordinal,occurred⟩ := original
  exact ⟨position,input,ordinal,event logs dummy occurred⟩

end ScalarIdentity

namespace Equality

def family (original : EqualityFamilyCandidate.Candidate program position world) (logs : (run program world).run.2 = (run target world).run.2) :
    EqualityFamilyCandidate.Candidate target position world := by
  have same := (trace_prefix_agrees logs position).symm
  refine {
    selection := Scalar.selection original.selection logs same
    draw := original.draw
    drawAt := original.drawAt
    input := original.input
    first := first original.first logs
    first_position := original.first_position
    ancestry := ?_
    rootsFit := original.rootsFit }
  constructor
  · intro column
    obtain ⟨index,realized⟩ := original.ancestry.sources column
    exact ⟨index,logs ▸ realized⟩
  · obtain ⟨index,realized⟩ := original.ancestry.helper
    exact ⟨index,logs ▸ realized⟩

def factor {input : Input} {ordinal : ℕ} {side : EqualityLookupFactorFixation.Side}
    (original : EqualityFactorCandidate.At program world input ordinal side) (logs : (run program world).run.2 = (run target world).run.2) :
    EqualityFactorCandidate.At target world input ordinal side := by
  refine ⟨original.value,original.world_eq,original.input_eq,original.ordinal_eq,original.side_eq,?_⟩
  have observed := original.observed
  unfold ProgramEqualityLookupFactors.Observed at observed ⊢
  rw [original.world_eq] at observed ⊢
  rw [←logs]
  exact observed

def candidate (original : EqualityFactorCandidate.Candidate program position world) (logs : (run program world).run.2 = (run target world).run.2) :
    EqualityFactorCandidate.Candidate target position world :=
  ⟨family original.family logs,factor original.compression logs,factor original.offset logs,original.y,original.r⟩

theorem residual (original : EqualityFactorCandidate.Candidate program position world) (logs : (run program world).run.2 = (run target world).run.2)
    (dummy : NativeRootMessage.Digest) :
    EqualityCandidateResidual.residual (candidate original logs) dummy = EqualityCandidateResidual.residual original dummy := by
  have same := (trace_prefix_agrees logs position).symm
  unfold EqualityCandidateResidual.residual EqualityCandidateResidual.scalar EqualityFamilyCandidate.sources EqualityFamilyCandidate.helpers
  simp only [same]
  rfl

theorem test (original : EqualityFactorCandidate.Candidate program position world) (logs : (run program world).run.2 = (run target world).run.2)
    (dummy : NativeRootMessage.Digest) :
    EqualityCandidateResidual.test (candidate original logs) dummy = EqualityCandidateResidual.test original dummy := by
  unfold EqualityCandidateResidual.test
  rw [residual]
  rfl

theorem kernel (original : EqualityFactorCandidate.Candidate program position world) (logs : (run program world).run.2 = (run target world).run.2)
    (dummy : NativeRootMessage.Digest) :
    EqualityCandidateKernel.Event (candidate original logs) dummy = EqualityCandidateKernel.Event original dummy := by
  funext other
  unfold EqualityCandidateKernel.Event
  rw [test]
  rfl

theorem event {input : Input} {ordinal : ℕ} (logs : (run program world).run.2 = (run target world).run.2) (dummy : NativeRootMessage.Digest)
    (original : EqualityClassKernel.Event program position input ordinal dummy world) :
    EqualityClassKernel.Event target position input ordinal dummy world := by
  obtain ⟨witness,occurred⟩ := original
  refine ⟨⟨candidate witness.val logs,witness.property⟩,?_⟩
  rw [kernel]
  exact occurred

theorem lifetime_event (logs : (run program world).run.2 = (run target world).run.2) (dummy : NativeRootMessage.Digest)
    (original : EqualityLifetime.Event program dummy world) : EqualityLifetime.Event target dummy world := by
  obtain ⟨position,input,ordinal,occurred⟩ := original
  exact ⟨position,input,ordinal,event logs dummy occurred⟩

end Equality

namespace Compression

def candidate (original : LookupSourceCandidate.Candidate program position world) (logs : (run program world).run.2 = (run target world).run.2) :
    LookupSourceCandidate.Candidate target position world := by
  have same := (trace_prefix_agrees logs position).symm
  refine ⟨original.ctx,original.body,original.allocation,original.origin,original.index,original.job,original.geometry,
    Scalar.parent original.parent logs same,original.registry,original.helper,original.requests,original.parentInput,
    original.draw,original.member,first original.first logs,original.first_position,?_⟩
  constructor
  · intro column
    obtain ⟨index,realized⟩ := original.ancestry.sources column
    exact ⟨index,logs ▸ realized⟩
  · obtain ⟨index,realized⟩ := original.ancestry.helper
    exact ⟨index,logs ▸ realized⟩

theorem sources (original : LookupSourceCandidate.Candidate program position world) (logs : (run program world).run.2 = (run target world).run.2)
    (dummy : NativeRootMessage.Digest) :
    LookupSourceCandidate.sources (candidate original logs) dummy = LookupSourceCandidate.sources original dummy := by
  have same := (trace_prefix_agrees logs position).symm
  unfold LookupSourceCandidate.sources
  simp only [same]
  rfl

theorem test (original : LookupSourceCandidate.Candidate program position world) (logs : (run program world).run.2 = (run target world).run.2)
    (dummy : NativeRootMessage.Digest) :
    LookupTupleTest.test (candidate original logs) dummy = LookupTupleTest.test original dummy := by
  unfold LookupTupleTest.test
  rw [sources]
  rfl

theorem kernel (original : LookupSourceCandidate.Candidate program position world) (logs : (run program world).run.2 = (run target world).run.2)
    (dummy : NativeRootMessage.Digest) :
    LookupCompressionKernel.Event (candidate original logs) dummy = LookupCompressionKernel.Event original dummy := by
  unfold LookupCompressionKernel.Event
  rw [test]
  rfl

end Compression

namespace Offset

def candidate (original : LookupOffsetCompressionFixation.Candidate program position world) (logs : (run program world).run.2 = (run target world).run.2) :
    LookupOffsetCompressionFixation.Candidate target position world :=
  ⟨⟨Compression.candidate original.source logs,original.grouped⟩,original.last,
    LookupReceiptLogs.mono world _ _ _ original.receipts (logs ▸ List.Sublist.refl _)⟩

theorem sources (original : LookupOffsetCompressionFixation.Candidate program position world) (logs : (run program world).run.2 = (run target world).run.2)
    (dummy : NativeRootMessage.Digest) :
    LookupSourceCandidate.sources (candidate original logs).source dummy = LookupSourceCandidate.sources original.source dummy :=
  Compression.sources original.source logs dummy

theorem test (original : LookupOffsetCompressionFixation.Candidate program position world) (logs : (run program world).run.2 = (run target world).run.2)
    (dummy : NativeRootMessage.Digest) (y : NativeExtensionFields.Goldilocks3) :
    LookupReciprocalStatement.test (candidate original logs).toCandidate dummy y = LookupReciprocalStatement.test original.toCandidate dummy y := by
  unfold LookupReciprocalStatement.test
  rw [sources]
  rfl

theorem kernel (original : LookupOffsetCompressionFixation.Candidate program position world) (logs : (run program world).run.2 = (run target world).run.2)
    (dummy : NativeRootMessage.Digest) :
    LookupOffsetKernel.Event (candidate original logs) dummy = LookupOffsetKernel.Event original dummy := by
  unfold LookupOffsetKernel.Event
  rw [test]
  rfl

theorem event {input : Input} {ordinal cost : ℕ} (logs : (run program world).run.2 = (run target world).run.2) (dummy : NativeRootMessage.Digest)
    (original : OffsetClassKernel.Event program position input ordinal cost dummy world) :
    OffsetClassKernel.Event target position input ordinal cost dummy world := by
  obtain ⟨witness,occurred⟩ := original
  refine ⟨⟨candidate witness.val logs,witness.property⟩,?_⟩
  rw [kernel]
  exact occurred

end Offset

namespace FirstCompression

def candidate (original : FirstCompressionCandidate.Candidate program position world) (logs : (run program world).run.2 = (run target world).run.2) :
    FirstCompressionCandidate.Candidate target position world :=
  ⟨Compression.candidate original.toCandidate logs,original.head,original.bounded⟩

end FirstCompression

end LookupTrace

/-- The native lookup tests retain the same parent, opening receipts, degree,
and first-read index on programs with identical oracle histories. -/
theorem trace_lookup {A B : Type} {p : Program A} {q : Program B} {w : World}
    (logs : (run p w).run.2 = (run q w).run.2) (dummy : NativeRootMessage.Digest) (h : lookupChecks p dummy w) :
    lookupChecks q dummy w := by
  rcases h with seed | sum | ident | eqn | ⟨pos,degree⟩
  · obtain ⟨pos,hit⟩ := (SeedOrderRiskBudget.bad_iff p w).mp seed
    apply Or.inl ((SeedOrderRiskBudget.bad_iff q w).mpr ⟨pos,?_⟩)
    simpa only [SeedOrderRiskBudget.event,CausalSeedExposure.event,PendingSeedQuote.event,CausalSeedExposure.firstRead,
      trace_request_agrees logs,trace_prefix_agrees logs] using hit
  · exact Or.inr (Or.inl (LookupTrace.ScalarSum.lifetime_event logs dummy sum))
  · exact Or.inr (Or.inr (Or.inl (LookupTrace.ScalarIdentity.lifetime_event logs dummy ident)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (LookupTrace.Equality.lifetime_event logs dummy eqn))))
  · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨pos,?_⟩)))
    rcases degree with ⟨c,small,hit⟩ | ⟨input,i,cost,small,hit⟩
    · exact Or.inl ⟨LookupTrace.FirstCompression.candidate c logs,small,
        (LookupTrace.Compression.kernel c.toCandidate logs dummy).symm ▸ hit⟩
    · exact Or.inr ⟨input,i,cost,small,LookupTrace.Offset.event logs dummy hit⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
