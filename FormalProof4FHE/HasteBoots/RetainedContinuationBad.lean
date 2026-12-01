module
public import FormalProof4FHE.HasteBoots.RetainedPaddedComparison
public import FormalProof4FHE.HasteBoots.RetainedPaddedExtraction
@[expose] public section

/-! Preserve an earlier authentication exception through the same supported
comparison/extraction bind, including skipped or rejected continuations. -/
namespace FormalProof4FHE.HasteBoots.RetainedContinuationBad
open OracleSpec OracleComp
noncomputable section

theorem preserves_bind {Before Memory State : Type} {Result : Memory → Type}
    (select : Before → Option Memory) (start : Before → State)
    (child : (memory : Memory) → State → ProbComp (Result memory))
    (finish : (memory : Memory) → Result memory → State) (property : State → Prop)
    (localFact : ∀ memory state result, result ∈ support (child memory state) →
      property state → property (finish memory result))
    (prior : ProbComp Before) (outcome : Before × Option (Sigma Result))
    (supported : outcome ∈ support (prior >>= DependentStageContinuation.program select start child))
    (incoming : property (start outcome.1)) :
    property (DependentStageContinuation.finalState start finish outcome) := by
  rw [support_bind] at supported
  obtain ⟨before, present⟩ := Set.mem_iUnion.mp supported
  obtain ⟨_, later⟩ := Set.mem_iUnion.mp present
  have same := DependentStageContinuation.predecessor select start child before outcome later
  exact DependentStageContinuation.preserves select start child finish property localFact
    before outcome later (by simpa only [same] using incoming)

section Comparison
variable {F Before Cfg Input Response Memory CommitMemory : Type}
  [Field F] [DecidableEq Input] [DecidableEq NativeRootMessage.Digest]
  [SampleableType NativeRootMessage.Digest]
  {H : Cfg → ℕ} {d b n : ℕ} {Helper Result : Memory → Type}
open NativeRootMessage (Digest)
open RetainedPaddedComparison

theorem comparison
    (base : Memory → PaddedLinear.Scheme F Input Digest Cfg Response Memory CommitMemory H (2*d+2) b n)
    (next : (memory : Memory) → PackedPBSComparisonStage.Scheme Cfg Input Memory (Helper memory) (Result memory) d)
    (get : Before → Option (Reconstruction base))
    (state : Before → CheckpointExecution.State (Input := Input) (Digest := Digest) (AmbientMatrixSource.Shape H))
    (dummy : Digest) (prior : ProbComp Before)
    (outcome : Before × Option (Sigma (Child base next)))
    (supported : outcome ∈ support (prior >>= finish base next get state dummy))
    (bad : CheckpointCollision.Bad (AmbientMatrixSource.Shape H) (state outcome.1)) :
    CheckpointCollision.Bad (AmbientMatrixSource.Shape H) (finalState base next state outcome) := by
  apply preserves_bind (select base get) state (child base next dummy)
    (fun _ result => result.2.2.2) (CheckpointCollision.Bad (AmbientMatrixSource.Shape H))
    ?_ prior outcome supported bad
  intro reconstructed initial result present incoming
  exact PackedPBSComparisonStage.bad_persistent (base reconstructed.1).encoding dummy
    (PaddedReconstructionComparison.stage (base reconstructed.1) (next reconstructed.1))
    reconstructed.2.1.1.1 reconstructed.2.2.1.2.memory initial incoming result present
end Comparison

section Extraction
variable {F Before Cfg Input Digest Response Memory CommitMemory Term FirstMessage Message : Type}
  [Field F] [DecidableEq F] [Fintype Term] [DecidableEq Input] [DecidableEq Digest]
  {H : Cfg → ℕ} {b n : ℕ}
open RetainedPaddedExtraction

variable (base : Before → Memory → PaddedPublicZeroCheck.Scheme F Unit Bool Term FirstMessage Message
  Input Digest Cfg Response Memory CommitMemory H b n)
  (get : Before → Option (Bool × Memory))
  (state : Before → CheckpointExecution.State (Input := Input) (Digest := Digest) (AmbientMatrixSource.Shape H))
  [SampleableType Digest] [SampleableType (Fin b → F)]
  [SampleableType (PackedZeroReduction.Points F n b)] [SampleableType (Fin b → Fin b → F)]
  [∀ before memory factor, SampleableType (InteractiveAuthenticatedOpening.TestMatrix F (2^((base before memory).code factor).front) b)]
  [∀ before memory factor, SampleableType (Fin ((base before memory).code factor).queries → Fin (2^H ((base before memory).tag factor)))]

theorem extraction (dummy : Digest) (prior : ProbComp Before)
    (outcome : Before × Option (Sigma (Child base)))
    (supported : outcome ∈ support (prior >>= finish base get state dummy))
    (bad : CheckpointCollision.Bad (AmbientMatrixSource.Shape H) (state outcome.1)) :
    CheckpointCollision.Bad (AmbientMatrixSource.Shape H) (finalState base state outcome) := by
  apply preserves_bind (select get) state (child base dummy)
    (fun _ result => result.2.2) (CheckpointCollision.Bad (AmbientMatrixSource.Shape H))
    ?_ prior outcome supported bad
  intro selected initial result present incoming
  exact PaddedPublicZeroCheck.bad_persistent (base selected.1 selected.2) dummy initial result present incoming
end Extraction

end
end FormalProof4FHE.HasteBoots.RetainedContinuationBad
