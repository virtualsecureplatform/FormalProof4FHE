module
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInputOpening
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchLookupFrames
@[expose] public section

/-! The known-input PCS and the first radix reconstruction PCS open the
same source. In the same enclosing history their accepted views use one
frozen raw word, even though the two queries and draws differ. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInputRadixSource
open NativeGoldPcsExecution (Context)
open NativeGoldPcsWorkers (Prepared)
open NativeRootMessage (Digest)
open InputIndexedOracle (World)
open NativeTranscript (Observation)
open OracleProgram (run)
open SingleOpeningRectangularAcceptance (View)
noncomputable section

theorem shared_views {dummy : Digest} {world : World} {history : List Observation}
    {left right : Context} {first second : Prepared}
    {leftOrigin : CacheBackedSingleOpening.Origin left} {rightOrigin : CacheBackedSingleOpening.Origin right}
    (a : View dummy left world first history leftOrigin)
    (b : View dummy right world second history rightOrigin)
    (parameters : left.parameters = right.parameters) (root : left.root = right.root) :
    a.context = b.context ∧ a.log = b.log ∧
      HEq (GoldCommonSourceTable.word left.parameters dummy a.context left.root a.log)
        (GoldCommonSourceTable.word right.parameters dummy b.context right.root b.log) ∧
      HEq (NativeGoldSingleCandidateSeparation.knownAt dummy a.context left.root left.parameters.code a.log)
        (NativeGoldSingleCandidateSeparation.knownAt dummy b.context right.root right.parameters.code b.log) := by
  have context : a.context = b.context := by
    have hashed := a.hashed
    rw [parameters, b.hashed] at hashed
    exact Option.some.inj hashed.symm
  have firstRoot := (NativeGoldPcsOpeningChecks.prepared_parameters left.tables left.parameters left.transcript left.root left.query
    left.claimed left.opening left.fieldFuel world first a.prepared).2.2
  have secondRoot := (NativeGoldPcsOpeningChecks.prepared_parameters right.tables right.parameters right.transcript right.root right.query
    right.claimed right.opening right.fieldFuel world second b.prepared).2.2
  have firstLog := SourceHistoryOwnerLog.of_snapshot dummy history a.context first.root 0 a.log (a.snapshots 0)
  have secondLog := SourceHistoryOwnerLog.of_snapshot dummy history b.context second.root 0 b.log (b.snapshots 0)
  rw [context, firstRoot, root] at firstLog
  rw [secondRoot] at secondLog
  have log := firstLog.symm.trans secondLog
  refine ⟨context, log, ?_, ?_⟩
  · have congruent (p q : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored)
        (same : p = q) (c r : Digest) (historyLog : NativeRootFamilySourceSelection.Log) :
        HEq (GoldCommonSourceTable.word p dummy c r historyLog)
          (GoldCommonSourceTable.word q dummy c r historyLog) := by
      cases same
      rfl
    rw [context, root, log]
    exact congruent _ _ parameters _ _ _
  · have congruent (p q : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored)
        (same : p = q) (c r : Digest) (historyLog : NativeRootFamilySourceSelection.Log) :
        HEq (NativeGoldSingleCandidateSeparation.knownAt dummy c r p.code historyLog)
          (NativeGoldSingleCandidateSeparation.knownAt dummy c r q.code historyLog) := by
      cases same
      rfl
    rw [context, root, log]
    exact congruent _ _ parameters _ _ _

/-- The two original receipt-zero calls identify the precise PCS context
parameters and commitment root needed by the common-word lemma. -/
theorem original_pair {Memory : Type} (ctx : NativeGoldKeySwitchProgram.Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (reached : NativeGoldKeySwitchProgram.Reached Memory)
    (result : NativeGoldKeySwitchExtraction.Outcome Memory)
    (computed : (run (NativeGoldKeySwitchProgram.program ctx single batch memory) world).run.1 = .verification reached result) :
    ∃ known reconstruction : NativeGoldRelationOpenings.Receipt Memory,
      known ∈ reached.product.front.input.receipts ∧ reconstruction ∈ reached.radix.linear.receipts ∧
      known.call.index = 0 ∧ reconstruction.call.index = 0 ∧
      known.call.source = reconstruction.call.source ∧
      reconstruction.call.query = reached.radix.linearWork.query ∧
      reached.context.proof.linear.values.val[0]? = some reconstruction.call.value ∧
      (∀ (dummy : Digest) (history : List Observation)
        (leftOrigin : CacheBackedSingleOpening.Origin (known.call.context ctx.front.tables ctx.front.fieldFuel known.before))
        (rightOrigin : CacheBackedSingleOpening.Origin (reconstruction.call.context reached.context.runtime.tables
          reached.context.runtime.fieldFuel reconstruction.before))
        (a : View dummy (known.call.context ctx.front.tables ctx.front.fieldFuel known.before)
          world known.work history leftOrigin)
        (b : View dummy (reconstruction.call.context reached.context.runtime.tables reached.context.runtime.fieldFuel reconstruction.before)
          world reconstruction.work history rightOrigin),
        a.context = b.context ∧ a.log = b.log ∧
          HEq (GoldCommonSourceTable.word known.call.source.parameters dummy a.context known.call.source.root a.log)
            (GoldCommonSourceTable.word reconstruction.call.source.parameters dummy b.context reconstruction.call.source.root b.log)) := by
  obtain ⟨known, reconstruction, knownMember, reconstructionMember, knownIndex, reconstructionIndex,
    source, _, _, reconstructionQuery, reconstructionValue, _, _, _, _⟩ :=
    NativeGoldKeySwitchLookupFrames.known_input_radix_receipts ctx single batch memory world reached result computed
  refine ⟨known, reconstruction, knownMember, reconstructionMember, knownIndex, reconstructionIndex,
    source, reconstructionQuery, reconstructionValue, ?_⟩
  intro dummy history leftOrigin rightOrigin a b
  have shared := shared_views a b (congrArg (fun key => key.parameters) source) (congrArg (fun key => key.root) source)
  exact ⟨shared.1, shared.2.1, shared.2.2.1⟩

open NativeBrakedownContext (Parameters) in
open NativeGoldBlockCode (Stored logSize) in
open NativeGoldKeySwitchInputNearDecoder (Subset subsetWord) in
private theorem transfer_fits (p q : Parameters Stored) (parameters : p = q)
    (leftPrimitive : GoldCommonSourceTable.Primitive p) (rightPrimitive : GoldCommonSourceTable.Primitive q)
    (dummy context root : Digest) (log : NativeRootFamilySourceSelection.Log)
    {drawCount : ℕ} (draw : Fin drawCount → Fin (2^logSize p.code))
    (index : Subset p)
    (fits : ∀ i row, subsetWord p leftPrimitive dummy context root log index (draw i) row =
      GoldCommonSourceTable.word p dummy context root log (draw i) row) :
    let positions := Finset.univ.image (fun i => Fin.cast (congrArg (fun r => 2^logSize r.code) parameters) (draw i))
    ∀ position ∈ positions, ∀ row,
      subsetWord q rightPrimitive dummy context root log (cast (congrArg (fun r => ↥(NativeGoldKeySwitchInputNearDecoder.Subset r)) parameters) index) position row =
        GoldCommonSourceTable.word q dummy context root log position row := by
  subst q
  dsimp only
  intro position member row
  obtain ⟨i, _, same⟩ := Finset.mem_image.mp member
  change draw i = position at same
  rw [←same]
  exact fits i row


open NativeBrakedownContext (Parameters) in
open NativeGoldBlockCode (Stored) in
open NativeGoldKeySwitchInputNearDecoder (subsetDecoder) in
/-- The transported subset decoder preserves the entire source cube across
the two parameter records. -/
theorem decoder_congr (p q : Parameters Stored) (parameters : p = q)
    (pPrimitive : GoldCommonSourceTable.Primitive p) (qPrimitive : GoldCommonSourceTable.Primitive q)
    (pCapacity : GoldCommonSourceTable.Capacity p) (qCapacity : GoldCommonSourceTable.Capacity q)
    (dummy context root : Digest) (history : List Observation)
    (pGeometry : GoldHistorySourceTable.Geometry p) (qGeometry : GoldHistorySourceTable.Geometry q)
    (index : NativeGoldKeySwitchInputNearDecoder.Subset p) :
    HEq (NativeGoldKeySwitchInputCandidate.source
      (subsetDecoder p pPrimitive pCapacity dummy p.numVariables.val (p.numVariables.val - p.leftVariables.val)
        pGeometry.2 pGeometry.1 index) context root history)
      (NativeGoldKeySwitchInputCandidate.source
        (subsetDecoder q qPrimitive qCapacity dummy q.numVariables.val (q.numVariables.val - q.leftVariables.val)
          qGeometry.2 qGeometry.1 (cast (congrArg (fun r => ↥(NativeGoldKeySwitchInputNearDecoder.Subset r)) parameters) index))
        context root history) := by
  subst q
  rfl

/-- A later accepted view of the same source evaluates the earlier subset
table as soon as its draw shares a message-length set of distinct columns. -/
theorem later_claim_of_overlap {dummy : Digest} {world : World} {history : List Observation}
    {left right : Context} {first second : Prepared}
    {leftOrigin : CacheBackedSingleOpening.Origin left} {rightOrigin : CacheBackedSingleOpening.Origin right}
    (a : View dummy left world first history leftOrigin)
    (b : View dummy right world second history rightOrigin)
    (parameters : left.parameters = right.parameters) (root : left.root = right.root)
    (index : NativeGoldKeySwitchInputNearDecoder.Subset left.parameters)
    (fits : ∀ i row, NativeGoldKeySwitchInputNearDecoder.subsetWord left.parameters leftOrigin.primitive
      dummy a.context left.root a.log index (a.draw i) row =
      GoldCommonSourceTable.word left.parameters dummy a.context left.root a.log (a.draw i) row) :
    let positionEq := congrArg (fun r : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored =>
      2^NativeGoldBlockCode.logSize r.code) parameters
    let earlier := Finset.univ.image (fun i => Fin.cast positionEq (a.draw i))
    let laterIndex := cast (congrArg (fun r => ↥(NativeGoldKeySwitchInputNearDecoder.Subset r)) parameters) index
    right.parameters.code.messageBlocks.val ≤ (earlier ∩ Finset.univ.image b.draw).card →
    SingleOpeningRectangularData.claimed right =
      matrixEvaluation (SingleOpeningRectangularData.left right world second b.prepared)
        (SingleOpeningRectangularData.right right world second b.prepared)
        (RectangularMatrixResponse.extractTable (GoldCommonSourceTable.domain right.parameters rightOrigin.primitive)
          rightOrigin.capacity (NativeGoldKeySwitchInputNearDecoder.subsetWord right.parameters rightOrigin.primitive
            dummy b.context right.root b.log laterIndex)) := by
  dsimp only
  intro overlap
  obtain ⟨context, log, _, _⟩ := shared_views a b parameters root
  rw [context, root, log] at fits
  have each := transfer_fits left.parameters right.parameters parameters leftOrigin.primitive rightOrigin.primitive
    dummy b.context right.root b.log a.draw index fits
  have raw := SingleOpeningSelectedWord.prepared_word dummy b.context right world second b.prepared rightOrigin b.log
  change SingleOpeningRectangularChecks.source right world second b.prepared
    (SingleOpeningRectangularChecks.Frozen dummy b.context second b.log) =
    GoldCommonSourceTable.word right.parameters dummy b.context right.root b.log at raw
  let domain := GoldCommonSourceTable.domain right.parameters rightOrigin.primitive
  let word := GoldCommonSourceTable.word right.parameters dummy b.context right.root b.log
  let laterIndex := cast (congrArg (fun r => ↥(NativeGoldKeySwitchInputNearDecoder.Subset r)) parameters) index
  let coefficients := ResponseCoefficients.sourceCandidate domain Finset.univ word laterIndex
  apply NativeGoldSingleCandidateSeparation.claim_eq_of_fitting_draws b _ coefficients ?_ overlap
  intro position member row
  rw [raw]
  exact each position member row


theorem later_fold_of_claim {dummy : Digest} {world : World} {history : List Observation}
    {right : Context} {second : Prepared} {rightOrigin : CacheBackedSingleOpening.Origin right}
    (b : View dummy right world second history rightOrigin)
    (index : NativeGoldKeySwitchInputNearDecoder.Subset right.parameters)
    (claim : SingleOpeningRectangularData.claimed right =
      matrixEvaluation (SingleOpeningRectangularData.left right world second b.prepared)
        (SingleOpeningRectangularData.right right world second b.prepared)
        (RectangularMatrixResponse.extractTable (GoldCommonSourceTable.domain right.parameters rightOrigin.primitive)
          rightOrigin.capacity (NativeGoldKeySwitchInputNearDecoder.subsetWord right.parameters rightOrigin.primitive
            dummy b.context right.root b.log index))) :
    let geom := SingleOpeningExtractedTableMeaning.prepared_dimensions right world second b.prepared
    ∃ actual : ExtensionQuery.Broadcast NativeFields.Goldilocks right.parameters.width.val right.parameters.numVariables.val,
      NativeGoldCoefficientsQuery.interpret right.parameters.width.val right.parameters.numVariables.val
        ⟨right.query.models, none⟩ = some actual ∧
      right.claimed.val.map NativeFieldRepresentation.goldValue = List.ofFn
        (actual.query.fold (NativeGoldKeySwitchInputCandidate.source
          (NativeGoldKeySwitchInputNearDecoder.subsetDecoder right.parameters rightOrigin.primitive rightOrigin.capacity dummy
            right.parameters.numVariables.val (right.parameters.numVariables.val - right.parameters.leftVariables.val)
            geom.2 geom.1 index) b.context right.root history)) := by
  obtain ⟨actual, read⟩ := QueryNativeInterpretationComplete.prepared right world second b.prepared
  refine ⟨actual, read, ?_⟩
  have rootEq := (NativeGoldPcsOpeningChecks.prepared_parameters right.tables right.parameters right.transcript right.root
    right.query right.claimed right.opening right.fieldFuel world second b.prepared).2.2
  have owner := SourceHistoryOwnerLog.of_snapshot dummy history b.context second.root 0 b.log (b.snapshots 0)
  rw [rootEq] at owner
  have geom := SingleOpeningExtractedTableMeaning.prepared_dimensions right world second b.prepared
  let table := RectangularMatrixResponse.extractTable (GoldCommonSourceTable.domain right.parameters rightOrigin.primitive)
    rightOrigin.capacity (NativeGoldKeySwitchInputNearDecoder.subsetWord right.parameters rightOrigin.primitive
      dummy b.context right.root b.log index)
  have folded := QueryRectangularNativeMeaning.fold_source_arity right.parameters right.query
    (right.parameters.numVariables.val - right.parameters.leftVariables.val) actual read geom.2 geom.1 table
  rw [SingleOpeningFixedResponseData.left_native right world second b.prepared,
    SingleOpeningFixedResponseData.right_native right world second b.prepared] at folded
  unfold NativeGoldKeySwitchInputCandidate.source NativeGoldKeySwitchInputNearDecoder.subsetDecoder
  rw [owner, ←NativeGoldSingleSourceMeaning.claimed_words right world second b.prepared]
  change List.ofFn (SingleOpeningRectangularData.claimed right) =
    List.ofFn (actual.query.fold (QueryReindex.source geom.1
      (QueryRectangularNativeMeaning.source right.parameters
        (right.parameters.numVariables.val - right.parameters.leftVariables.val) geom.2 table)))
  rw [folded]
  exact congrArg List.ofFn claim


/-- The later native claim words evaluate the shared subset decoder at the
later receipt's own interpreted query. -/
theorem later_fold_of_overlap {dummy : Digest} {world : World} {history : List Observation}
    {left right : Context} {first second : Prepared}
    {leftOrigin : CacheBackedSingleOpening.Origin left} {rightOrigin : CacheBackedSingleOpening.Origin right}
    (a : View dummy left world first history leftOrigin)
    (b : View dummy right world second history rightOrigin)
    (parameters : left.parameters = right.parameters) (root : left.root = right.root)
    (index : NativeGoldKeySwitchInputNearDecoder.Subset left.parameters)
    (fits : ∀ i row, NativeGoldKeySwitchInputNearDecoder.subsetWord left.parameters leftOrigin.primitive
      dummy a.context left.root a.log index (a.draw i) row =
      GoldCommonSourceTable.word left.parameters dummy a.context left.root a.log (a.draw i) row) :
    let positionEq := congrArg (fun r : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored =>
      2^NativeGoldBlockCode.logSize r.code) parameters
    let earlier := Finset.univ.image (fun i => Fin.cast positionEq (a.draw i))
    let laterIndex := cast (congrArg (fun r => ↥(NativeGoldKeySwitchInputNearDecoder.Subset r)) parameters) index
    let geom := SingleOpeningExtractedTableMeaning.prepared_dimensions right world second b.prepared
    right.parameters.code.messageBlocks.val ≤ (earlier ∩ Finset.univ.image b.draw).card →
    ∃ actual : ExtensionQuery.Broadcast NativeFields.Goldilocks right.parameters.width.val right.parameters.numVariables.val,
      NativeGoldCoefficientsQuery.interpret right.parameters.width.val right.parameters.numVariables.val
        ⟨right.query.models, none⟩ = some actual ∧
      right.claimed.val.map NativeFieldRepresentation.goldValue = List.ofFn
        (actual.query.fold (NativeGoldKeySwitchInputCandidate.source
          (NativeGoldKeySwitchInputNearDecoder.subsetDecoder right.parameters rightOrigin.primitive rightOrigin.capacity dummy
            right.parameters.numVariables.val (right.parameters.numVariables.val - right.parameters.leftVariables.val)
            geom.2 geom.1 laterIndex) b.context right.root history)) :=
  fun overlap => later_fold_of_claim b _ (later_claim_of_overlap a b parameters root index fits overlap)

end
end FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInputRadixSource
