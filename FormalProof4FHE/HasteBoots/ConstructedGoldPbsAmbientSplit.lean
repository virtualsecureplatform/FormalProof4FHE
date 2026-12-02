module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsStageSplit
@[expose] public section

/-! Stage split of a wrong output of the calibrated native Goldilocks PBS
verifier against an arbitrary truthful history containing the verifier's
observations. The single-PCS source view, the shared hash `Bad` and the
selected owner log are taken in that ambient history, not in the verifier's
own log: `NativeRootFamilyLifetime.Bad` is only known to persist along
truthful prefix extension, so the verifier-local event of
`ConstructedGoldPbsStageSplit` is not transported to a machine history.
Deterministic only; the reference is arbitrary and no residual is bounded. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsAmbientSplit
open ConstructedGoldPbsExperiment (Reference claimedOutput claimedAccumulator)
open ConstructedGoldPbsStageSplit (BlindResidual cipher_getD output_getD)
open ConstructedGoldClassicalStandardEntry (program original)
open ConstructedGoldClassicalKeySwitchEntry (Prefix)
open ConstructedGoldClassicalExtractionObligations (nativeContext initialized_native)
open ConstructedGoldClassicalExtractionOrigin (context origin)
open ConstructedGoldClassicalExtractionSource (initialized_models)
open ConstructedGoldClassicalExtractionSourceOutput (radius)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work shape)
open NativeGoldRelationOpenings (Progress)
open NativeGoldPackedShape (Admitted)
open NativeGoldKeySwitchMeaning (cipher output)
open NativeGoldExtractionRecovery (Algebraic)
open NativeGoldExtractionObligations (WrongValue query)
open NativeFields (Goldilocks goldilocksModulus)
open NativeBlindRotation (Cipher)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

/-- The rectangular view of the final single-PCS call in a given history. -/
abbrev View {Memory : Type} (dummy : Digest) (ctx : ConstructedGoldClassicalKeySwitchEntry.Context Memory) (world : World)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (prepared : NativeGoldPcsWorkers.Prepared)
    (history : List Observation) :=
  SingleOpeningRectangularAcceptance.View dummy (context ctx prior reached work) world prepared history (origin ctx prior reached work)

/-- The final extraction candidate decoded from the source frozen in `history`. -/
def candidate {Memory : Type} (dummy : Digest) (ctx : ConstructedGoldClassicalKeySwitchEntry.Context Memory) (memory : Memory)
    (world : World) (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (ConstructedGoldClassicalKeySwitchEntry.program ctx memory) world).run.1 =
      .verification prior (.verification reached (.verification work (.done progress))))
    {prepared : NativeGoldPcsWorkers.Prepared} {history : List Observation}
    (view : View dummy ctx world prior reached work prepared history) (radius : ℕ) :
    MatrixFold.Cube work.claim.query.length → Fin ((nativeContext ctx prior reached).input.parameters 0).width.val → Goldilocks :=
  QueryReindex.source (congrArg List.length (initialized_models ctx memory world prior reached work progress computed)).symm
    (NativeGoldSingleSourceMeaning.View.cube view radius)

/-- The claimed opening value is not the evaluation of the table extracted from that source. -/
def OpeningError {Memory : Type} (dummy : Digest) (ctx : ConstructedGoldClassicalKeySwitchEntry.Context Memory) (world : World)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) {prepared : NativeGoldPcsWorkers.Prepared}
    {history : List Observation} (view : View dummy ctx world prior reached work prepared history) : Prop :=
  SingleOpeningRectangularData.claimed (context ctx prior reached work) ≠
    matrixEvaluation (SingleOpeningRectangularData.left (context ctx prior reached work) world prepared view.prepared)
      (SingleOpeningRectangularData.right (context ctx prior reached work) world prepared view.prepared) (view.table radius)

theorem wrong_value_iff {Memory : Type} (dummy : Digest) (ctx : ConstructedGoldClassicalKeySwitchEntry.Context Memory)
    (memory : Memory) (world : World) (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (ConstructedGoldClassicalKeySwitchEntry.program ctx memory) world).run.1 =
      .verification prior (.verification reached (.verification work (.done progress))))
    {prepared : NativeGoldPcsWorkers.Prepared} {history : List Observation}
    (view : View dummy ctx world prior reached work prepared history) :
    WrongValue (nativeContext ctx prior reached) work (candidate dummy ctx memory world prior reached work progress computed view radius) ↔
      OpeningError dummy ctx world prior reached work view := by
  have folded : (query (nativeContext ctx prior reached) work).fold
      (candidate dummy ctx memory world prior reached work progress computed view radius) =
      matrixEvaluation (SingleOpeningRectangularData.left (context ctx prior reached work) world prepared view.prepared)
        (SingleOpeningRectangularData.right (context ctx prior reached work) world prepared view.prepared) (view.table radius) :=
    (NativeGoldSingleSourceMeaning.fold_models _ _ _ (initialized_models ctx memory world prior reached work progress computed).symm _).trans
      (NativeGoldSingleSourceMeaning.View.fold_cube view radius)
  unfold WrongValue OpeningError
  rw [folded]
  let answer := matrixEvaluation (SingleOpeningRectangularData.left (context ctx prior reached work) world prepared view.prepared)
    (SingleOpeningRectangularData.right (context ctx prior reached work) world prepared view.prepared) (view.table radius)
  change ((context ctx prior reached work).claimed.val.map NativeFieldRepresentation.goldValue ≠ List.ofFn answer) ↔
    SingleOpeningRectangularData.claimed (context ctx prior reached work) ≠ answer
  rw [←NativeGoldSingleSourceMeaning.claimed_words (context ctx prior reached work) world prepared view.prepared]
  exact List.ofFn_injective.ne_iff

/-- The accepted final single-PCS call has a view in every truthful history
containing the verifier's observations, unless framing or the shared hash
state of that history fails. -/
theorem view_or_bad {Memory : Type} (dummy : Digest) (ctx : ConstructedGoldClassicalKeySwitchEntry.Context Memory)
    (memory : Memory) (world : World) (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (ConstructedGoldClassicalKeySwitchEntry.program ctx memory) world).run.1 =
      .verification prior (.verification reached (.verification work (.done progress))))
    (history : List Observation) (truthful : ObservationReplay.Agrees world history)
    (observed : (run (ConstructedGoldClassicalKeySwitchEntry.program ctx memory) world).run.2.Sublist history) :
    ¬SingleOpeningAvailability.Framed (context ctx prior reached work) ∨ NativeRootFamilyLifetime.Bad dummy history ∨
      ∃ prepared, Nonempty (View dummy ctx world prior reached work prepared history) := by
  classical
  obtain ⟨prepared,completion,executed,accepted,_,inner,_⟩ :=
    ConstructedGoldClassicalExtractionOrigin.initialized ctx memory world prior reached work progress computed
  by_cases framed : SingleOpeningAvailability.Framed (context ctx prior reached work)
  · right
    rcases SingleOpeningRectangularAcceptance.accepted_view_or_bad dummy (context ctx prior reached work) world prepared
        (origin ctx prior reached work) history ctx.monomial.accumulator.radix.ntt.single
        (nativeContext ctx prior reached).workerFuel reached.completed.batches.memory
        ⟨framed,completion,progress.parent,executed,accepted,inner.trans observed⟩ truthful with view | bad
    · exact Or.inr ⟨prepared,view⟩
    · exact Or.inl bad
  · exact Or.inl framed

/-- (b) The increment decoded from the source frozen in `history` is not the
canonical signed key-switch increment of the claimed accumulator. -/
def IncrementResidual {Memory : Type} (dummy : Digest) (ctx : ConstructedGoldClassicalStandardEntry.Context Memory) (memory : Memory)
    (world : World) (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    {prepared : NativeGoldPcsWorkers.Prepared} {history : List Observation}
    (view : View dummy (original ctx) world prior reached work prepared history) (reference : Reference) : Prop :=
  ∃ size : 2^work.claim.query.length*((nativeContext (original ctx) prior reached).input.parameters 0).width.val = 2*1024,
    (NativeGoldExtractionCandidateCipher.increment (nativeContext (original ctx) prior reached) work size
      (candidate dummy (original ctx) memory world prior reached work progress computed view radius) :
        Cipher goldilocksModulus 1024) ≠
      CanonicalKeySwitch.increment 5 reference.key.switching (claimedAccumulator ctx false)

/-- The ZeroCheck event of the final extraction for the same candidate. -/
def AlgebraicResidual {Memory : Type} (dummy : Digest) (ctx : ConstructedGoldClassicalStandardEntry.Context Memory) (memory : Memory)
    (world : World) (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    {prepared : NativeGoldPcsWorkers.Prepared} {history : List Observation}
    (view : View dummy (original ctx) world prior reached work prepared history) : Prop :=
  let native := nativeContext (original ctx) prior reached
  ∃ info, ∃ admitted : Admitted (shape native), ∃ draw first claim points,
    ∃ facts : NativeGoldSingleFirstData.Facts world (shape native) native.input.proof.extraction.zero work.machine.inner draw first claim points,
      ∃ (count : native.input.proof.extraction.zero.first.val.length = (shape native).width.val)
        (widths : ∀ message ∈ native.input.proof.extraction.zero.first.val, message.val.length = info.degree+1),
        Algebraic native world work info admitted draw first claim points facts count widths
          (candidate dummy (original ctx) memory world prior reached work progress computed view radius)

/-- The three source-level events for one view in `history`. -/
def ViewResidual {Memory : Type} (dummy : Digest) (ctx : ConstructedGoldClassicalStandardEntry.Context Memory) (memory : Memory)
    (world : World) (history : List Observation) (prior : Prefix Memory) (reached : Reached Memory) (work : Work)
    (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    (reference : Reference) : Prop :=
  ∃ (prepared : NativeGoldPcsWorkers.Prepared) (view : View dummy (original ctx) world prior reached work prepared history),
    SourceHistoryOwnerLog.selected history view.context work.terminal.source.root = view.log ∧
    (IncrementResidual dummy ctx memory world prior reached work progress computed view reference ∨
      AlgebraicResidual dummy ctx memory world prior reached work progress computed view ∨
      OpeningError dummy (original ctx) world prior reached work view)

/-- A wrong output with the claimed accumulator equal to the reference blind
rotation gives one of the three source-level events for every view. -/
theorem view_residual {Memory : Type} (dummy : Digest) (ctx : ConstructedGoldClassicalStandardEntry.Context Memory) (memory : Memory)
    (world : World) (history : List Observation) (prior : Prefix Memory) (reached : Reached Memory) (work : Work)
    (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    (reference : Reference) (wrong : claimedOutput ctx.statement ≠ reference.output)
    (blind : claimedAccumulator ctx = reference.accumulator)
    {prepared : NativeGoldPcsWorkers.Prepared} (view : View dummy (original ctx) world prior reached work prepared history) :
    ViewResidual dummy ctx memory world history prior reached work progress computed reference := by
  let native := nativeContext (original ctx) prior reached
  let source := candidate dummy (original ctx) memory world prior reached work progress computed view radius
  obtain ⟨info,_,_,_,_,admitted,draw,first,claim,points,facts,_,_,count,widths,shapeBound,nonzero,coverage⟩ :=
    ConstructedGoldClassicalExtractionRecovery.initialized_output (original ctx) memory world prior reached work progress computed
  obtain ⟨size,_⟩ := NativeGoldExtractionCandidateCipher.initialized native (original ctx).monomial.accumulator.radix.ntt.single
    reached.completed.batches.memory world work progress
    (initialized_native (original ctx) memory world prior reached work progress computed)
  let increment := NativeGoldExtractionCandidateCipher.increment native work size source
  obtain ⟨otherSize,accSize,outSize,reduce⟩ := coverage increment 5 13 reference.key.switching
  have same : NativeGoldExtractionCells.candidate native work otherSize increment = source :=
    NativeGoldExtractionCandidateCipher.candidate_increment native work otherSize source
  have sources := ConstructedGoldClassicalKeySwitchEntry.initialized_sources (original ctx) memory world prior reached work progress computed
  have accumulator : cipher 1024 native.input.accumulator.val accSize = claimedAccumulator ctx :=
    cipher_getD 1024 _ _ accSize (congrArg (·.val) sources.1)
  have claimed : output native.input outSize = claimedOutput ctx.statement := output_getD _ outSize
  have differs : claimedOutput ctx.statement ≠ NativeKeySwitch.extract (by decide : 728 ≤ 1024)
      (CanonicalKeySwitch.switch 5 reference.key.switching (NativePBS.bias (claimedAccumulator ctx))) := by
    rw [blind]
    exact wrong
  rw [← accumulator,← claimed] at differs
  refine ⟨prepared,view,NativeGoldSingleSourceMeaning.View.selected_log view,?_⟩
  rcases reduce differs with product | algebraic | opening
  · left
    refine ⟨size,?_⟩
    rw [← accumulator]
    exact product
  · right; left
    rw [same] at algebraic
    exact ⟨info,admitted,draw,first,claim,points,facts,count,widths,algebraic⟩
  · right; right
    rw [same] at opening
    exact (wrong_value_iff dummy (original ctx) memory world prior reached work progress computed view).mp opening

/-- A wrong claimed output of an accepted calibrated run observed in a
truthful history is a wrong claimed accumulator, a framing failure, the
shared hash `Bad` of that history, or a source-level event in that history. -/
theorem split {Memory : Type} (dummy : Digest) (ctx : ConstructedGoldClassicalStandardEntry.Context Memory) (memory : Memory)
    (world : World) (history : List Observation) (truthful : ObservationReplay.Agrees world history)
    (observed : (run (program ctx memory) world).run.2.Sublist history)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    (reference : Reference) (wrong : claimedOutput ctx.statement ≠ reference.output) :
    NativeRootFamilyLifetime.Bad dummy history ∨ BlindResidual ctx reference ∨
      ¬SingleOpeningAvailability.Framed (context (original ctx) prior reached work) ∨
      ViewResidual dummy ctx memory world history prior reached work progress computed reference := by
  by_cases blind : claimedAccumulator ctx = reference.accumulator
  · rcases view_or_bad dummy (original ctx) memory world prior reached work progress computed history truthful observed with
      framing | bad | ⟨prepared,⟨view⟩⟩
    · exact Or.inr (Or.inr (Or.inl framing))
    · exact Or.inl bad
    · exact Or.inr (Or.inr (Or.inr
        (view_residual dummy ctx memory world history prior reached work progress computed reference wrong blind view)))
  · exact Or.inr (Or.inl blind)

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsAmbientSplit
