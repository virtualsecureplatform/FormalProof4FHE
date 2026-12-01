module
public import FormalProof4FHE.HasteBoots.NativeFinalNearbySubset
public import FormalProof4FHE.HasteBoots.NativeFinalColumnCases
public import FormalProof4FHE.HasteBoots.NativeFinalNoNearbyColumns
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInputRadixSource
@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeFinalPublicReconstruction
open NativeRootMessage (Digest)
open NativeFields (Goldilocks)
open InputIndexedOracle (World Input)
open OracleProgram (Program run runPrefix)
open NativeGoldPcsExecution (Context)
open NativeFinalPairedAvailability (AtCut AcceptedReceipt)
open NativeFinalFixedResponse (Coefficients Near recovered)
open NativeGoldKeySwitchInputNearDecoder (Subset subsetDecoder)
open NativeGoldKeySwitchInputOpening (openingContext)
open InputIndexedOracle (law)
open MeasureTheory
noncomputable section
local instance : DecidableEq Digest := NativeGoldColumnAuthentication.digestDecidableEq

def PublicFold (pcs : Context) (words : List NativeFieldRepresentation.GoldWord) : Prop :=
  let arity := pcs.parameters.numVariables.val
  let width := pcs.parameters.width.val
  ∃ actual : ExtensionQuery.Broadcast Goldilocks width arity,
    NativeGoldCoefficientsQuery.interpret width arity ⟨pcs.query.models, none⟩ = some actual ∧
    pcs.claimed.val.map NativeFieldRepresentation.goldValue = List.ofFn
      (actual.query.fold (fun cell => NativeGoldPackedMeaning.value ⟨arity, width, words⟩
        (FlatMatrixFold.index arity cell).val))

def SubsetErasure {A Memory : Type} (program : Program A) (world : World) (dummy : Digest)
    (pcs : Context) (origin : CacheBackedSingleOpening.Origin pcs) : Prop :=
  let arity := pcs.parameters.numVariables.val
  let back := arity - pcs.parameters.leftVariables.val
  ∃ (length : pcs.parameters.code.messageLength.val = 2^back)
    (shape : arity = pcs.parameters.leftVariables.val + back)
    (index : Subset pcs.parameters) (position : ℕ),
    NativeGoldKeySwitchInputLifetime.Event (Memory := Memory) program pcs.parameters.width
      (subsetDecoder pcs.parameters origin.primitive origin.capacity dummy arity back length shape index) dummy position world

theorem subset_erasure_congr {A Memory : Type} (program : Program A) (world : World) (dummy : Digest)
    (left right : Context) (parameters : left.parameters = right.parameters)
    (leftOrigin : CacheBackedSingleOpening.Origin left) (rightOrigin : CacheBackedSingleOpening.Origin right) :
    SubsetErasure (Memory := Memory) program world dummy left leftOrigin ↔
      SubsetErasure (Memory := Memory) program world dummy right rightOrigin := by
  cases left
  cases right
  simp only at parameters
  cases parameters
  rfl

theorem subset_erasure_or_receipt_lifetime {A Memory : Type} (program : Program A) (dummy : Digest)
    (pcs : Context) (origin : CacheBackedSingleOpening.Origin pcs)
    (domain : 2^NativeGoldBlockCode.logSize pcs.parameters.code = 32)
    (message : pcs.parameters.code.messageBlocks.val = 8) (width : pcs.parameters.width.val = 4) :
    law {world | SubsetErasure (Memory := Memory) program world dummy pcs origin ∨
      ProgramReceiptCoverage.Bad program world ∨ ProgramReceiptCollision.Bad program world} ≤
      ((∫⁻ world, ((run program world).run.2.length : ENNReal) * ((1 : ENNReal)/2^220) ∂law) +
        ∫⁻ world, ProgramReceiptCoverage.totalCharge program world ∂law) +
        ∫⁻ world, ProgramReceiptCollision.totalCharge program world ∂law := by
  by_cases geometry : ∃ (_ : pcs.parameters.code.messageLength.val =
        2^(pcs.parameters.numVariables.val - pcs.parameters.leftVariables.val)),
      pcs.parameters.numVariables.val = pcs.parameters.leftVariables.val +
        (pcs.parameters.numVariables.val - pcs.parameters.leftVariables.val)
  · obtain ⟨length, shape⟩ := geometry
    refine le_trans (measure_mono ?_) (NativeGoldKeySwitchInputNearDecoder.subset_lifetime_bound
      (Memory := Memory) program pcs.parameters origin.primitive origin.capacity dummy _ _ length shape domain message width)
    rintro world (⟨_, _, index, position, erased⟩ | receipt)
    · exact Or.inl ⟨index, position, erased⟩
    · exact Or.inr receipt
  · refine (measure_mono (t := ({world | ProgramReceiptCoverage.Bad program world} ∪
      {world | ProgramReceiptCollision.Bad program world})) ?_).trans ?_
    · rintro world (⟨length, shape, _⟩ | receipt)
      · exact False.elim (geometry ⟨length, shape⟩)
      · exact receipt
    · exact (measure_union_le _ _).trans (add_le_add
        ((ProgramReceiptCoverage.bad_le program).trans le_add_self)
        (ProgramReceiptCollision.bad_le program))

theorem subset_erasure_lifetime {A Memory : Type} (program : Program A) (dummy : Digest)
    (pcs : Context) (origin : CacheBackedSingleOpening.Origin pcs)
    (domain : 2^NativeGoldBlockCode.logSize pcs.parameters.code = 32)
    (message : pcs.parameters.code.messageBlocks.val = 8) (width : pcs.parameters.width.val = 4) :
    law {world | SubsetErasure (Memory := Memory) program world dummy pcs origin} ≤
      ((∫⁻ world, ((run program world).run.2.length : ENNReal) * ((1 : ENNReal)/2^220) ∂law) +
        ∫⁻ world, ProgramReceiptCoverage.totalCharge program world ∂law) +
        ∫⁻ world, ProgramReceiptCollision.totalCharge program world ∂law := by
  exact (measure_mono (fun _ event => Or.inl event)).trans
    (subset_erasure_or_receipt_lifetime (Memory := Memory) program dummy pcs origin domain message width)

/-- On the two genuine native receipts, a dense nearby checkpoint gives
the public reconstruction fold or one of the two bounded exceptions. -/
theorem native_nearby {A Memory LeftMemory RightMemory : Type} (program : Program A) (world : World)
    (ctx : NativeGoldKeySwitchProgram.Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (reached : NativeGoldKeySwitchProgram.Reached Memory)
    (result : NativeGoldKeySwitchExtraction.Outcome Memory)
    (computed : (run (NativeGoldKeySwitchProgram.program ctx single batch memory) world).run.1 = .verification reached result)
    (observed : (run (NativeGoldKeySwitchProgram.program ctx single batch memory) world).run.2.Sublist (run program world).run.2)
    (framed : NativeTranscriptFraming.Framed ctx.front.parent)
    (accumulator : ctx.front.input.accumulator.val.length ≤ 2048) (output : ctx.front.input.outputA.val.length ≤ 728)
    (positive : (ctx.front.input.parameters 3).width.val ≠ 0)
    (receipt : NativeGoldRelationOpenings.Receipt Memory) (member : receipt ∈ reached.product.front.input.receipts)
    (dummy : Digest) (allocated : Context)
    (early late : Input) (right : Context)
    (first : AtCut program dummy world (receipt.call.context ctx.front.tables ctx.front.fieldFuel receipt.before) early)
    (second : AtCut program dummy world right late)
    (leftReceipt : AcceptedReceipt (Memory := LeftMemory) program world
      (receipt.call.context ctx.front.tables ctx.front.fieldFuel receipt.before) early)
    (rightReceipt : AcceptedReceipt (Memory := RightMemory) program world right late)
    (parameters : receipt.call.source.parameters = right.parameters)
    (root : receipt.call.source.root = right.root)
    (fixed : receipt.call.source.parameters = allocated.parameters)
    (messages : receipt.call.source.parameters.code.messageBlocks.val = 8)
    (reference : Coefficients (receipt.call.context ctx.front.tables ctx.front.fieldFuel receipt.before))
    (near : Near first leftReceipt.origin leftReceipt.size reference)
    (dense : 16 ≤ (recovered dummy first.decoded first.source).card)
    (safe : ¬ CheckpointAvailability.Disagreement NativeGoldColumnAuthentication.encoding dummy
      NativeMerkleShapeFamily.shape (NativeGoldBatchFamilyAvailability.reconstructed dummy (run program world).run.2))
    (coverage : ¬ ProgramReceiptCoverage.Bad program world) (collision : ¬ ProgramReceiptCollision.Bad program world)
    (provenance : Input → Input → Context → Prop := fun _ _ _ => True)
    (bound : provenance early late right := by trivial) :
    PublicFold right reached.product.front.table.values ∨
      NativeFinalFixedResponse.PairedFailure program dummy allocated world provenance ∨
      SubsetErasure (Memory := Memory) program world dummy
        (receipt.call.context ctx.front.tables ctx.front.fieldFuel receipt.before) leftReceipt.origin := by
  let front := reached.product.front
  let input := NativeGoldKeySwitchPrefix.inputContext ctx.front front.bound front.table
  let left := openingContext input receipt
  by_cases claims : NativeFinalFixedResponse.Claim left leftReceipt.origin leftReceipt.size reference ∧
      NativeFinalFixedResponse.Claim right rightReceipt.origin rightReceipt.size
        (cast (NativeFinalFixedResponse.coefficientsType parameters) reference)
  · obtain ⟨inputRun, inputLog, tableBuilt, source, query, evaluated, checked⟩ :=
      NativeFinalNearbySubset.native_known_input program world ctx single batch memory reached result computed observed receipt member
    have native := NativeGoldKeySwitchProgram.program_origin ctx single batch memory world reached result computed
    have origin := NativeGoldKeySwitchPrefix.program_origin ctx.front single batch memory world front reached.product.ntt
      reached.product.context _ native.front
    have inputFramed : NativeTranscriptFraming.Framed input.parent :=
      NativeTranscriptFraming.of_extension framed (NativeGoldKeySwitchBindingFrames.binding ctx.front.parent ctx.front.input
        world front.bound origin.bound accumulator output)
    have tableFacts := NativeGoldKeySwitchTables.input_spec ctx.front.input front.table origin.table
    have accumulatorLength := tableFacts.1
    have values := tableFacts.2.1
    have tableSize : input.table.values.length ≤ 2048 := by
      change front.table.values.length ≤ 2048
      rw [values, List.length_append, List.length_map, List.length_take]
      omega
    obtain ⟨index, represents, equal | erasure⟩ :=
      NativeFinalNearbySubset.known_input_reference_or_erasure program input single memory world front.work front.input receipt
        inputRun inputLog inputFramed tableSize tableBuilt positive source query evaluated checked dummy early first leftReceipt.origin
        leftReceipt.size messages reference near dense claims.1 coverage collision
    · left
      let leftPrepared := (NativeGoldPcsProgram.completed_origin left single input.workerFuel receipt.memory world
        receipt.work receipt.completion checked.1).prepared
      let leftGeometry := SingleOpeningExtractedTableMeaning.prepared_dimensions left world receipt.work leftPrepared
      have inputOrigin := NativeGoldKeySwitchInput.program_origin input single memory world front.work (.done front.input) inputRun
      have hashed := first.contextAt
      have leftParams : left.parameters = input.input.parameters 3 := congrArg (fun key => key.parameters) source
      change (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row left.parameters) world).run.1 =
        some first.decoded.field.data.context at hashed
      rw [leftParams, NativeGoldKeySwitchInputOpening.bound_context input world front.work inputOrigin.1] at hashed
      have context := (Option.some.inj hashed).symm
      have leftRoot : (receipt.call.context ctx.front.tables ctx.front.fieldFuel receipt.before).root =
          input.input.proof.input := congrArg (fun key => key.root) source
      have publicEq := NativeFinalNearbySubset.referenceCube_eq_public first leftReceipt.origin leftReceipt.size messages reference
        index represents _ _ leftGeometry.2 leftGeometry.1 input.table.values (by rw [context, leftRoot]; exact equal)
      obtain ⟨_, completion, _, executed, _, _⟩ := rightReceipt.accepted
      have rightPrepared := (NativeGoldPcsProgram.completed_origin right rightReceipt.choose rightReceipt.fuel
        rightReceipt.memory world rightReceipt.work completion executed).prepared
      have rightMessages : right.parameters.code.messageBlocks.val = 8 := by rw [← parameters]; exact messages
      have rightArity : right.parameters.numVariables.val = left.parameters.numVariables.val :=
        congrArg (fun p => p.numVariables.val) parameters.symm
      have rightLength : right.parameters.code.messageLength.val =
          2^(left.parameters.numVariables.val - left.parameters.leftVariables.val) := by
        rw [← parameters]
        exact leftGeometry.2
      have rightShape : left.parameters.numVariables.val =
          right.parameters.leftVariables.val + (left.parameters.numVariables.val - left.parameters.leftVariables.val) := by
        rw [← parameters]
        exact leftGeometry.1
      obtain ⟨actual, read⟩ := QueryNativeInterpretationComplete.prepared right world rightReceipt.work rightPrepared
      refine ⟨actual, read, ?_⟩
      generalize right.parameters.numVariables.val = arity at actual read rightArity ⊢
      cases rightArity
      exact NativeFinalNearbySubset.reconstruction_fold_public left right parameters leftReceipt.origin.capacity rightReceipt.origin
        rightReceipt.size rightMessages _ _ leftGeometry.2 rightLength leftGeometry.1 rightShape reference input.table.values
        publicEq claims.2 rightReceipt.work rightPrepared actual read
    · right
      right
      obtain ⟨position, event⟩ := erasure
      exact ⟨_, _, index, position, event⟩
  · exact Or.inr (Or.inl ⟨left, right, early, late, first, second, LeftMemory, RightMemory,
      leftReceipt, rightReceipt, parameters, reference, fixed, root, messages, safe, near, claims, bound⟩)

theorem public_fold_of_subset_claim {dummy : Digest} {world : World} {history : List NativeTranscript.Observation}
    {left right : Context} {first second : NativeGoldPcsWorkers.Prepared}
    {leftOrigin : CacheBackedSingleOpening.Origin left} {rightOrigin : CacheBackedSingleOpening.Origin right}
    (a : SingleOpeningRectangularAcceptance.View dummy left world first history leftOrigin)
    (b : SingleOpeningRectangularAcceptance.View dummy right world second history rightOrigin)
    (parameters : left.parameters = right.parameters) (root : left.root = right.root)
    (index : Subset left.parameters)
    (claim : let translated := cast (congrArg (fun r => ↥(Subset r)) parameters) index
      SingleOpeningRectangularData.claimed right =
        matrixEvaluation (SingleOpeningRectangularData.left right world second b.prepared)
          (SingleOpeningRectangularData.right right world second b.prepared)
          (RectangularMatrixResponse.extractTable (GoldCommonSourceTable.domain right.parameters rightOrigin.primitive)
            rightOrigin.capacity (NativeGoldKeySwitchInputNearDecoder.subsetWord right.parameters rightOrigin.primitive
              dummy b.context right.root b.log translated)))
    (words : List NativeFieldRepresentation.GoldWord)
    (equal : let geom := SingleOpeningExtractedTableMeaning.prepared_dimensions left world first a.prepared
      NativeGoldKeySwitchInputCandidate.difference
        (subsetDecoder left.parameters leftOrigin.primitive leftOrigin.capacity dummy left.parameters.numVariables.val
          (left.parameters.numVariables.val - left.parameters.leftVariables.val) geom.2 geom.1 index)
        a.context left.root history words = 0) :
    PublicFold right words := by
  let translated := cast (congrArg (fun r => ↥(Subset r)) parameters) index
  obtain ⟨actual, read, folded⟩ := NativeGoldKeySwitchInputRadixSource.later_fold_of_claim b translated claim
  dsimp only [translated] at folded
  have context := (NativeGoldKeySwitchInputRadixSource.shared_views a b parameters root).1
  have congruent := NativeGoldKeySwitchInputRadixSource.decoder_congr left.parameters right.parameters parameters
    leftOrigin.primitive rightOrigin.primitive leftOrigin.capacity rightOrigin.capacity dummy a.context left.root history
    (SingleOpeningExtractedTableMeaning.prepared_dimensions left world first a.prepared)
    (SingleOpeningExtractedTableMeaning.prepared_dimensions right world second b.prepared) index
  rw [← context, ← root] at folded
  refine ⟨actual, read, ?_⟩
  cases left
  cases right
  simp only at parameters
  cases parameters
  rw [← eq_of_heq congruent] at folded
  refine folded.trans (congrArg (fun source => List.ofFn (actual.query.fold source)) ?_)
  funext cell
  exact sub_eq_zero.mp (congrFun equal cell)

/-- Equal full matching sets carry the earlier interpolant to every
later sampled column, regardless of how many samples are shared. -/
theorem same_hits_later_claim {A LeftMemory RightMemory : Type} {program : Program A} {world : World}
    {dummy : Digest} {left right : Context} {early late : Input}
    (first : AtCut program dummy world left early) (second : AtCut program dummy world right late)
    (a : AcceptedReceipt (Memory := LeftMemory) program world left early)
    (b : AcceptedReceipt (Memory := RightMemory) program world right late)
    (leftView : SingleOpeningRectangularAcceptance.View dummy left world a.work (run program world).run.2 a.origin)
    (rightView : SingleOpeningRectangularAcceptance.View dummy right world b.work (run program world).run.2 b.origin)
    (parameters : left.parameters = right.parameters) (root : left.root = right.root)
    (same : HEq (NativeFinalNoNearbyColumns.nativeHits dummy left a.origin.primitive first.decoded first.source a.receipt.state)
      (NativeFinalNoNearbyColumns.nativeHits dummy right b.origin.primitive second.decoded second.source b.receipt.state))
    (separated : ¬ NativeGoldSingleCandidateSeparation.matrixBad left a.origin.primitive
      (NativeFinalNoNearbyColumns.recovered dummy left first.decoded first.source)
      (SingleOpeningConcreteColumnFamily.source dummy left first.decoded first.source)
      (SingleOpeningRecoveredMatrix.random left a.receipt.state))
    (index : Subset left.parameters)
    (fits : ∀ i row, NativeGoldKeySwitchInputNearDecoder.subsetWord left.parameters a.origin.primitive
      dummy leftView.context left.root leftView.log index (leftView.draw i) row =
      GoldCommonSourceTable.word left.parameters dummy leftView.context left.root leftView.log (leftView.draw i) row)
    (leftEnough : left.parameters.code.messageBlocks.val ≤ (Finset.univ.image leftView.draw).card)
    (rightEnough : right.parameters.code.messageBlocks.val ≤ (Finset.univ.image rightView.draw).card)
    (safe : ¬ CheckpointAvailability.Disagreement NativeGoldColumnAuthentication.encoding dummy
      NativeMerkleShapeFamily.shape (NativeGoldBatchFamilyAvailability.reconstructed dummy (run program world).run.2)) :
    let translated := cast (congrArg (fun r => ↥(Subset r)) parameters) index
    SingleOpeningRectangularData.claimed right =
      matrixEvaluation (SingleOpeningRectangularData.left right world b.work rightView.prepared)
        (SingleOpeningRectangularData.right right world b.work rightView.prepared)
        (RectangularMatrixResponse.extractTable (GoldCommonSourceTable.domain right.parameters b.origin.primitive)
          b.origin.capacity (NativeGoldKeySwitchInputNearDecoder.subsetWord right.parameters b.origin.primitive
            dummy rightView.context right.root rightView.log translated)) := by
  obtain ⟨leftContext, leftLog⟩ := NativeFinalNoNearbyColumns.view_snapshot first a leftView
  obtain ⟨context, log, _, _⟩ := NativeGoldKeySwitchInputRadixSource.shared_views leftView rightView parameters root
  have leftDraws := NativeFinalNoNearbyColumns.view_draws_matching first a leftView safe
  have rightDraws := NativeFinalNoNearbyColumns.view_draws_matching second b rightView safe
  let domain := GoldCommonSourceTable.domain left.parameters a.origin.primitive
  let raw := SingleOpeningConcreteColumnFamily.source dummy left first.decoded first.source
  let known := NativeFinalNoNearbyColumns.recovered dummy left first.decoded first.source
  let coeff := ResponseCoefficients.sourceCandidate domain Finset.univ
    (GoldCommonSourceTable.word left.parameters dummy leftView.context left.root leftView.log) index
  have rawLeft : GoldCommonSourceTable.word left.parameters dummy leftView.context left.root leftView.log = raw := by
    unfold raw SingleOpeningConcreteColumnFamily.source
    rw [leftContext, leftLog, ← first.rootAt]
    rfl
  have fitPoints : ∀ pos ∈ Finset.univ.image leftView.draw, ∀ row,
      BlockEncoder.encode domain (coeff row) pos = raw pos row := by
    intro pos member row
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp member
    rw [← rawLeft]
    exact fits i row
  have cover : Finset.univ.image leftView.draw ⊆
      NativeFinalNoNearbyColumns.nativeHits dummy left a.origin.primitive first.decoded first.source a.receipt.state := by
    intro pos mem
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp mem
    exact leftDraws i
  have matched := NativeFinalNoNearbyColumns.prescribed_matching left a.origin.primitive known raw _ _ separated
    (Finset.univ.image leftView.draw) cover leftEnough coeff fitPoints
  have sourceRight := SingleOpeningSelectedWord.prepared_word dummy rightView.context right world b.work rightView.prepared b.origin rightView.log
  cases left
  cases right
  simp only at parameters
  cases parameters
  have supportEq := eq_of_heq same
  have rightFit : ∀ pos ∈ Finset.univ.image rightView.draw, ∀ row,
      BlockEncoder.encode domain (coeff row) pos = raw pos row := by
    intro pos mem row
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp mem
    have hit := rightDraws i
    rw [← supportEq] at hit
    change _ ∈ NativeFinalNoNearbyColumns.matching _ _ known raw _ _ at hit
    rw [matched] at hit
    exact ((NativeFinalNoNearbyColumns.mem_fitting _ _ known raw coeff _).mp hit).2 row
  have rawRight := rawLeft
  rw [context, root, log] at rawRight
  have preparedRaw : _ = raw := sourceRight.trans rawRight
  let columns := Finset.univ.image rightView.draw
  have cardinality : (columns ∩ Finset.univ.image rightView.draw).card = columns.card := by
    change (columns ∩ columns).card = columns.card
    rw [Finset.inter_self]
  have enough := rightEnough.trans_eq cardinality.symm
  have claimed := NativeGoldSingleCandidateSeparation.claim_eq_of_fitting_draws rightView columns coeff
    (fun pos mem row => (rightFit pos mem row).trans (congrFun (congrFun preparedRaw pos) row).symm) enough
  dsimp only [coeff, domain] at claimed
  simp only at root
  cases root
  rw [context, log] at claimed
  exact claimed

/-- The known-input decoder determines the later public fold once the two
accepted draws share a full interpolation subset. -/
theorem public_fold_of_overlap {dummy : Digest} {world : World} {history : List NativeTranscript.Observation}
    {left right : Context} {first second : NativeGoldPcsWorkers.Prepared}
    {leftOrigin : CacheBackedSingleOpening.Origin left} {rightOrigin : CacheBackedSingleOpening.Origin right}
    (a : SingleOpeningRectangularAcceptance.View dummy left world first history leftOrigin)
    (b : SingleOpeningRectangularAcceptance.View dummy right world second history rightOrigin)
    (parameters : left.parameters = right.parameters) (root : left.root = right.root)
    (index : Subset left.parameters)
    (fits : ∀ i row, NativeGoldKeySwitchInputNearDecoder.subsetWord left.parameters leftOrigin.primitive
      dummy a.context left.root a.log index (a.draw i) row =
      GoldCommonSourceTable.word left.parameters dummy a.context left.root a.log (a.draw i) row)
    (overlap : right.parameters.code.messageBlocks.val ≤
      (Finset.univ.image (fun i => Fin.cast (congrArg (fun r => 2^NativeGoldBlockCode.logSize r.code) parameters)
        (a.draw i)) ∩ Finset.univ.image b.draw).card)
    (words : List NativeFieldRepresentation.GoldWord)
    (equal : let geom := SingleOpeningExtractedTableMeaning.prepared_dimensions left world first a.prepared
      NativeGoldKeySwitchInputCandidate.difference
        (subsetDecoder left.parameters leftOrigin.primitive leftOrigin.capacity dummy left.parameters.numVariables.val
          (left.parameters.numVariables.val - left.parameters.leftVariables.val) geom.2 geom.1 index)
        a.context left.root history words = 0) :
    PublicFold right words :=
  public_fold_of_subset_claim a b parameters root index
    (NativeGoldKeySwitchInputRadixSource.later_claim_of_overlap a b parameters root index fits overlap) words equal

/-- Apply the public-input comparison to the decoder selected by the
original known-input receipt. -/
theorem known_input_decoder_or_erasure {A Memory : Type} {P : Prop} (program : Program A)
    (ctx : NativeGoldKeySwitchInput.Context) (single : NativeGoldPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (work : NativeGoldKeySwitchInput.Work)
    (progress : NativeGoldRelationOpenings.Progress Memory) (receipt : NativeGoldRelationOpenings.Receipt Memory)
    (computed : (run (NativeGoldKeySwitchInput.program ctx single memory) world).run.1 = .verification work (.done progress))
    (observed : (run (NativeGoldKeySwitchInput.program ctx single memory) world).run.2.Sublist (run program world).run.2)
    (framed : NativeTranscriptFraming.Framed ctx.parent) (tableSize : ctx.table.values.length ≤ 2048)
    (constructed : NativeGoldKeySwitchTables.input ctx.input = some ctx.table)
    (positive : (ctx.input.parameters 3).width.val ≠ 0)
    (source : receipt.call.source = ⟨ctx.input.parameters 3, ctx.input.proof.input⟩)
    (query : receipt.call.query = work.query)
    (evaluated : NativeGoldPackedFold.evaluate ctx.table work.sampled.pairs = some receipt.call.value.val)
    (dummy : Digest) (leftOrigin : CacheBackedSingleOpening.Origin (openingContext ctx receipt))
    (a : SingleOpeningRectangularAcceptance.View dummy (openingContext ctx receipt) world receipt.work
      (run program world).run.2 leftOrigin)
    (accepted : SingleOpeningAvailability.Accepted world (run program world).run.2 (openingContext ctx receipt)
      single ctx.workerFuel receipt.memory receipt.work)
    (enough : (openingContext ctx receipt).parameters.code.messageBlocks.val ≤ (Finset.univ.image a.draw).card)
    (transfer : ∀ index : Subset (openingContext ctx receipt).parameters,
      (∀ i row, NativeGoldKeySwitchInputNearDecoder.subsetWord (openingContext ctx receipt).parameters leftOrigin.primitive
        dummy a.context (openingContext ctx receipt).root a.log index (a.draw i) row =
        GoldCommonSourceTable.word (openingContext ctx receipt).parameters dummy a.context
          (openingContext ctx receipt).root a.log (a.draw i) row) →
      (let pcs := openingContext ctx receipt
       let geom := SingleOpeningExtractedTableMeaning.prepared_dimensions pcs world receipt.work a.prepared
       NativeGoldKeySwitchInputCandidate.difference (subsetDecoder pcs.parameters leftOrigin.primitive leftOrigin.capacity dummy
          pcs.parameters.numVariables.val (pcs.parameters.numVariables.val - pcs.parameters.leftVariables.val) geom.2 geom.1 index)
          a.context pcs.root (run program world).run.2 ctx.table.values = 0) → P)
    (separated : ¬ NativeGoldSingleCandidateSeparation.matrixBad (openingContext ctx receipt) leftOrigin.primitive
      (NativeGoldSingleCandidateSeparation.knownAt dummy a.context (openingContext ctx receipt).root
        (openingContext ctx receipt).parameters.code a.log)
      (SingleOpeningRectangularChecks.source (openingContext ctx receipt) world receipt.work a.prepared
        (SingleOpeningRectangularChecks.Frozen dummy a.context receipt.work a.log))
      (SingleOpeningRectangularData.Weights (openingContext ctx receipt) world receipt.work a.prepared receipt.work.random))
    (safe : ¬ CheckpointAvailability.Disagreement NativeGoldColumnAuthentication.encoding dummy
      NativeMerkleShapeFamily.shape (NativeGoldBatchFamilyAvailability.reconstructed dummy (run program world).run.2))
    (coverage : ¬ ProgramReceiptCoverage.Bad program world) (collision : ¬ ProgramReceiptCollision.Bad program world) :
    P ∨ SubsetErasure (Memory := Memory) program world dummy (openingContext ctx receipt) leftOrigin := by
  obtain ⟨index, fits, agrees | erasure⟩ :=
    NativeGoldKeySwitchInputOpening.receipt_subset_reference_or_erasure program ctx single memory world work progress receipt
      computed observed framed tableSize constructed positive source query evaluated dummy leftOrigin a accepted safe coverage collision
      enough separated
  · left
    have original := NativeGoldKeySwitchInput.program_origin ctx single memory world work (.done progress) computed
    have provenance := NativeGoldKeySwitchInputOpening.view_source ctx world work receipt original.1 source
      (run program world).run.2 dummy leftOrigin a
    exact transfer index
      (by simpa only [provenance.1, provenance.2.1] using fits)
      (by simpa only [provenance.1, provenance.2.1] using agrees)
  · right
    obtain ⟨position, event⟩ := erasure
    exact ⟨_, _, index, position, event⟩

/-- The known-input receipt identifies a fitting subset decoder whose
entire source table equals the public reference, or exposes an erasure. -/
theorem known_input_public_subset_or_erasure {A Memory : Type} (program : Program A)
    (ctx : NativeGoldKeySwitchInput.Context) (single : NativeGoldPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (work : NativeGoldKeySwitchInput.Work)
    (progress : NativeGoldRelationOpenings.Progress Memory) (receipt : NativeGoldRelationOpenings.Receipt Memory)
    (computed : (run (NativeGoldKeySwitchInput.program ctx single memory) world).run.1 = .verification work (.done progress))
    (observed : (run (NativeGoldKeySwitchInput.program ctx single memory) world).run.2.Sublist (run program world).run.2)
    (framed : NativeTranscriptFraming.Framed ctx.parent) (tableSize : ctx.table.values.length ≤ 2048)
    (constructed : NativeGoldKeySwitchTables.input ctx.input = some ctx.table)
    (positive : (ctx.input.parameters 3).width.val ≠ 0)
    (source : receipt.call.source = ⟨ctx.input.parameters 3, ctx.input.proof.input⟩)
    (query : receipt.call.query = work.query)
    (evaluated : NativeGoldPackedFold.evaluate ctx.table work.sampled.pairs = some receipt.call.value.val)
    (dummy : Digest) (leftOrigin : CacheBackedSingleOpening.Origin (openingContext ctx receipt))
    (a : SingleOpeningRectangularAcceptance.View dummy (openingContext ctx receipt) world receipt.work
      (run program world).run.2 leftOrigin)
    (accepted : SingleOpeningAvailability.Accepted world (run program world).run.2 (openingContext ctx receipt)
      single ctx.workerFuel receipt.memory receipt.work)
    (enough : (openingContext ctx receipt).parameters.code.messageBlocks.val ≤ (Finset.univ.image a.draw).card)
    (separated : ¬ NativeGoldSingleCandidateSeparation.matrixBad (openingContext ctx receipt) leftOrigin.primitive
      (NativeGoldSingleCandidateSeparation.knownAt dummy a.context (openingContext ctx receipt).root
        (openingContext ctx receipt).parameters.code a.log)
      (SingleOpeningRectangularChecks.source (openingContext ctx receipt) world receipt.work a.prepared
        (SingleOpeningRectangularChecks.Frozen dummy a.context receipt.work a.log))
      (SingleOpeningRectangularData.Weights (openingContext ctx receipt) world receipt.work a.prepared receipt.work.random))
    (safe : ¬ CheckpointAvailability.Disagreement NativeGoldColumnAuthentication.encoding dummy
      NativeMerkleShapeFamily.shape (NativeGoldBatchFamilyAvailability.reconstructed dummy (run program world).run.2))
    (coverage : ¬ ProgramReceiptCoverage.Bad program world) (collision : ¬ ProgramReceiptCollision.Bad program world) :
    (∃ index : Subset (openingContext ctx receipt).parameters,
      (∀ i row, NativeGoldKeySwitchInputNearDecoder.subsetWord (openingContext ctx receipt).parameters leftOrigin.primitive
        dummy a.context (openingContext ctx receipt).root a.log index (a.draw i) row =
        GoldCommonSourceTable.word (openingContext ctx receipt).parameters dummy a.context
          (openingContext ctx receipt).root a.log (a.draw i) row) ∧
      (let pcs := openingContext ctx receipt
       let geom := SingleOpeningExtractedTableMeaning.prepared_dimensions pcs world receipt.work a.prepared
       NativeGoldKeySwitchInputCandidate.difference (subsetDecoder pcs.parameters leftOrigin.primitive leftOrigin.capacity dummy
          pcs.parameters.numVariables.val (pcs.parameters.numVariables.val - pcs.parameters.leftVariables.val) geom.2 geom.1 index)
          a.context pcs.root (run program world).run.2 ctx.table.values = 0)) ∨
      SubsetErasure (Memory := Memory) program world dummy (openingContext ctx receipt) leftOrigin :=
  known_input_decoder_or_erasure program ctx single memory world work progress receipt computed observed framed tableSize
    constructed positive source query evaluated dummy leftOrigin a accepted enough
    (fun index fits equal => ⟨index, fits, equal⟩) separated safe coverage collision

private theorem typed_reindex {height count : ℕ} (bits : height = 5) (quota : count = 128)
    (values : List ℕ) (draw : Fin count → Fin (2^height))
    (typed : NativeGoldPcsDraws.typed height count values = some draw) :
    NativeGoldPcsDraws.typed 5 128 values = some
      (fun i => Fin.cast (congrArg (fun h => 2^h) bits) (draw (Fin.cast quota.symm i))) := by
  subst height
  subst count
  exact typed

theorem view_raw_draw {A Memory : Type} {program : Program A} {world : World}
    {dummy : Digest} {pcs : Context} {key : Input}
    (evidence : AcceptedReceipt (Memory := Memory) program world pcs key)
    (view : SingleOpeningRectangularAcceptance.View dummy pcs world evidence.work
      (run program world).run.2 evidence.origin)
    (bits : NativeGoldBlockCode.logSize pcs.parameters.code = 5) :
    NativeFinalColumnOverlapLifetime.nativeDraw key world =
      fun i => Fin.cast (congrArg (fun h => 2^h) bits) (view.draw (Fin.cast evidence.quota.symm i)) := by
  obtain ⟨receipt⟩ := SingleOpeningSamplingReceipt.ofSampled pcs world evidence.work view.sample view.sampled
  have same := (NativeGoldPcsColumns.Outcome.columns.inj (receipt.columns.symm.trans evidence.receipt.columns)).2.2.2
  have typed := typed_reindex bits evidence.quota view.sample.draws view.draw view.typed
  rw [same] at typed
  exact (congrArg (fun key => NativeFinalColumnOverlapLifetime.nativeDraw key world) evidence.keyEq).symm.trans
    (NativeGoldKeySwitchInputRadixQuote.raw_draw_of_receipt pcs world evidence.receipt evidence.domain evidence.quota _ typed)

private theorem reindexed_support {n m : ℕ} (e : Fin n ≃ Fin 32) (d : Fin 128 ≃ Fin m)
    (draw : Fin m → Fin n) :
    (Finset.univ.image draw).map e.toEmbedding = Finset.univ.image (fun i => e (draw (d i))) := by
  rw [Finset.map_eq_image, Finset.image_image]
  change Finset.univ.image (e ∘ draw) = Finset.univ.image ((e ∘ draw) ∘ d)
  rw [← Finset.image_image (f := (d : Fin 128 → Fin m)) (g := (e ∘ draw)), Finset.image_univ_equiv]

theorem view_overlap {A LeftMemory RightMemory : Type} {program : Program A} {world : World}
    {dummy : Digest} {left right : Context} {early late : Input}
    (first : AcceptedReceipt (Memory := LeftMemory) program world left early)
    (second : AcceptedReceipt (Memory := RightMemory) program world right late)
    (a : SingleOpeningRectangularAcceptance.View dummy left world first.work (run program world).run.2 first.origin)
    (b : SingleOpeningRectangularAcceptance.View dummy right world second.work (run program world).run.2 second.origin)
    (parameters : left.parameters = right.parameters)
    (leftBits : NativeGoldBlockCode.logSize left.parameters.code = 5)
    (rightBits : NativeGoldBlockCode.logSize right.parameters.code = 5) :
    (Finset.univ.image (fun i => Fin.cast (congrArg (fun r => 2^NativeGoldBlockCode.logSize r.code) parameters)
        (a.draw i)) ∩ Finset.univ.image b.draw).card =
      (Finset.univ.image (NativeFinalColumnOverlapLifetime.nativeDraw early world) ∩
        Finset.univ.image (NativeFinalColumnOverlapLifetime.nativeDraw late world)).card := by
  let position := finCongr (congrArg (fun h => 2^h) rightBits)
  let earlier := fun i => Fin.cast (congrArg (fun r => 2^NativeGoldBlockCode.logSize r.code) parameters) (a.draw i)
  let firstSet := Finset.univ.image earlier
  let secondSet := Finset.univ.image b.draw
  have firstMap : firstSet.map position.toEmbedding =
      Finset.univ.image (NativeFinalColumnOverlapLifetime.nativeDraw early world) := by
    rw [reindexed_support position (finCongr first.quota.symm) earlier, view_raw_draw first a leftBits]
    congr
  have secondMap : secondSet.map position.toEmbedding =
      Finset.univ.image (NativeFinalColumnOverlapLifetime.nativeDraw late world) := by
    rw [reindexed_support position (finCongr second.quota.symm) b.draw, view_raw_draw second b rightBits]
    rfl
  change (firstSet ∩ secondSet).card = _
  rw [← firstMap, ← secondMap, ← Finset.map_inter, Finset.card_map]

theorem view_support {A Memory : Type} {program : Program A} {world : World}
    {dummy : Digest} {ctx : Context} {key : Input}
    (receipt : AcceptedReceipt (Memory := Memory) program world ctx key)
    (view : SingleOpeningRectangularAcceptance.View dummy ctx world receipt.work (run program world).run.2 receipt.origin)
    (bits : NativeGoldBlockCode.logSize ctx.parameters.code = 5) :
    (Finset.univ.image view.draw).card =
      (Finset.univ.image (NativeFinalColumnOverlapLifetime.nativeDraw key world)).card := by
  have support := reindexed_support (finCongr (congrArg (fun h => 2^h) bits))
    (finCongr receipt.quota.symm) view.draw
  change _ = Finset.univ.image (fun i => Fin.cast (congrArg (fun h => 2^h) bits)
    (view.draw (Fin.cast receipt.quota.symm i))) at support
  have cards := congrArg Finset.card support
  rw [← view_raw_draw receipt view bits, Finset.card_map] at cards
  exact cards

/-- The fitting subset decoder of an earlier native receipt equals the public input. -/
def PublicInputSubsetFit {A : Type} (program : Program A) (world : World)
    (dummy : Digest) (early : Input) (left : Context) (cut : AtCut program dummy world left early)
    (origin : CacheBackedSingleOpening.Origin left)
    (size : 2^NativeGoldBlockCode.logSize left.parameters.code = 32)
    (quota : left.parameters.queries.val = 128)
    (words : List NativeFieldRepresentation.GoldWord) : Prop :=
  ∃ (work : NativeGoldPcsWorkers.Prepared)
    (view : SingleOpeningRectangularAcceptance.View dummy left world work (run program world).run.2 origin)
    (index : Subset left.parameters),
    view.context = cut.decoded.field.data.context ∧ view.log = cut.source ∧
    NativeFinalColumnOverlapLifetime.nativeDraw early world =
      (fun i => Fin.cast size (view.draw (Fin.cast quota.symm i))) ∧
    (∀ i row, NativeGoldKeySwitchInputNearDecoder.subsetWord left.parameters origin.primitive
      dummy view.context left.root view.log index (view.draw i) row =
      GoldCommonSourceTable.word left.parameters dummy view.context left.root view.log (view.draw i) row) ∧
    let geometry := SingleOpeningExtractedTableMeaning.prepared_dimensions left world work view.prepared
    NativeGoldKeySwitchInputCandidate.difference
      (subsetDecoder left.parameters origin.primitive origin.capacity dummy left.parameters.numVariables.val
        (left.parameters.numVariables.val - left.parameters.leftVariables.val) geometry.2 geometry.1 index)
      view.context left.root (run program world).run.2 words = 0

/-- The public-reference decoder's coefficient table fits every position
in the actual earlier ordered draw, on the snapshot of that key. -/
theorem PublicInputSubsetFit.fits_native_draw {A : Type} {program : Program A} {world : World}
    {dummy : Digest} {early : Input} {left : Context} {cut : AtCut program dummy world left early}
    {origin : CacheBackedSingleOpening.Origin left}
    {size : 2^NativeGoldBlockCode.logSize left.parameters.code = 32}
    {quota : left.parameters.queries.val = 128} {words : List NativeFieldRepresentation.GoldWord}
    (certificate : PublicInputSubsetFit program world dummy early left cut origin size quota words)
    (bits : NativeGoldBlockCode.logSize left.parameters.code = 5) :
    let parameters := left.parameters
    let back := parameters.numVariables.val - parameters.leftVariables.val
    ∃ (coeff : NativeFinalNoNearbyColumns.Coefficients left)
      (length : parameters.code.messageLength.val = 2^back)
      (shape : parameters.numVariables.val = parameters.leftVariables.val + back),
      (∀ index, Fin.cast size.symm (NativeFinalColumnOverlapLifetime.nativeDraw early world index) ∈
        NativeFinalNoNearbyColumns.fitting left origin.primitive
          (NativeFinalNoNearbyColumns.recovered dummy left cut.decoded cut.source)
          (SingleOpeningConcreteColumnFamily.source dummy left cut.decoded cut.source) coeff) ∧
      (let domain := GoldCommonSourceTable.domain parameters origin.primitive
       let table := RectangularMatrixResponse.extractTable domain origin.capacity
         (fun position row => BlockEncoder.encode domain (coeff row) position)
       QueryReindex.source shape (QueryRectangularNativeMeaning.source parameters back length table)) =
        (fun cell => NativeGoldPackedMeaning.value ⟨parameters.numVariables.val, parameters.width.val, words⟩
          (FlatMatrixFold.index parameters.numVariables.val cell).val) := by
  obtain ⟨work, view, selected, contextAt, logAt, drawAt, fits, publicEqual⟩ := certificate
  let domain := GoldCommonSourceTable.domain left.parameters origin.primitive
  let raw := GoldCommonSourceTable.word left.parameters dummy view.context left.root view.log
  let coeff := ResponseCoefficients.sourceCandidate domain Finset.univ raw selected
  let geometry := SingleOpeningExtractedTableMeaning.prepared_dimensions left world work view.prepared
  refine ⟨coeff, geometry.2, geometry.1, ?_, ?_⟩
  · intro index
    let position := view.draw (Fin.cast quota.symm index)
    have draw : NativeFinalColumnOverlapLifetime.nativeDraw early world index = Fin.cast size position :=
      congrFun drawAt index
    have uncast : Fin.cast size.symm (NativeFinalColumnOverlapLifetime.nativeDraw early world index) = position :=
      Fin.ext (congrArg (fun column : Fin 32 => column.val) draw)
    rw [uncast]
    apply (NativeFinalNoNearbyColumns.mem_fitting left origin.primitive _ _ coeff position).mpr
    constructor
    · apply (NativeFinalNoNearbyColumns.known_reindex dummy left cut.decoded cut.source bits size position).mpr
      rw [← draw]
      exact cut.inside index
    · intro row
      change BlockEncoder.encode domain (coeff row) position =
        GoldCommonSourceTable.word left.parameters dummy cut.decoded.field.data.context
          cut.decoded.field.data.root cut.source position row
      rw [← contextAt, cut.rootAt, ← logAt]
      exact fits (Fin.cast quota.symm index) row
  · have retained := SingleOpeningFirstFieldSource.recover_append dummy (runPrefix cut.read.position program world).run.2
      ((run program world).run.2.drop cut.read.position) cut.decoded.field cut.source cut.frozen
    rw [cut.read.history, List.take_append_drop] at retained
    have owner := SourceHistoryOwnerLog.single_recovered dummy (run program world).run.2 cut.decoded.field
      (SingleOpeningFirstFieldSource.linked_field_parsed _ _ cut.parsed) cut.source retained
    rw [← contextAt, cut.rootAt, ← logAt] at owner
    unfold NativeGoldKeySwitchInputCandidate.difference NativeGoldKeySwitchInputCandidate.source at publicEqual
    rw [owner] at publicEqual
    funext cell lane
    exact sub_eq_zero.mp (congrFun (congrFun publicEqual cell) lane)

/-- Eight distinct positions in the earlier draw identify at most one
coefficient table that fits the frozen source on those positions. -/
theorem frozen_fit_unique_of_draw (ctx : Context) (origin : CacheBackedSingleOpening.Origin ctx)
    (known : Finset (Fin (2^NativeGoldBlockCode.logSize ctx.parameters.code)))
    (raw : NativeFinalNoNearbyColumns.Raw ctx)
    (first second : NativeFinalNoNearbyColumns.Coefficients ctx)
    (messages : ctx.parameters.code.messageBlocks.val = 8)
    (draw : Fin 128 → Fin (2^NativeGoldBlockCode.logSize ctx.parameters.code))
    (enough : 8 ≤ (Finset.univ.image draw).card)
    (left : ∀ i, draw i ∈ NativeFinalNoNearbyColumns.fitting ctx origin.primitive known raw first)
    (right : ∀ i, draw i ∈ NativeFinalNoNearbyColumns.fitting ctx origin.primitive known raw second) :
    first = second := by
  by_contra different
  have bound := (NativeFinalNoNearbyColumns.conflicting_fitting_sets ctx origin.primitive known raw
    first second messages different).1
  have included : Finset.univ.image draw ⊆
      NativeFinalNoNearbyColumns.fitting ctx origin.primitive known raw first ∩
      NativeFinalNoNearbyColumns.fitting ctx origin.primitive known raw second := by
    intro position member
    obtain ⟨index, _, rfl⟩ := Finset.mem_image.mp member
    exact Finset.mem_inter.mpr ⟨left index, right index⟩
  exact (Nat.not_le_of_lt (by decide : 7 < 8)) (enough.trans ((Finset.card_le_card included).trans bound))

/-- A checked input key and the public-reference fit of its accepted receipt. -/
def PublicInputFitAt {A : Type} (program : Program A) (world : World) (dummy : Digest)
    (early : Input) (words : List NativeFieldRepresentation.GoldWord) : Prop :=
  ∃ (left : Context) (cut : AtCut program dummy world left early)
    (origin : CacheBackedSingleOpening.Origin left)
    (size : 2^NativeGoldBlockCode.logSize left.parameters.code = 32)
    (quota : left.parameters.queries.val = 128),
    PublicInputSubsetFit program world dummy early left cut origin size quota words

/-- The full earlier matching support is the fitting support of a
coefficient table that extracts to the public input. -/
theorem public_input_fit_identifies_matching_support {A M : Type}
    {program : Program A} {world : World} {dummy : Digest} {early : Input} {left : Context}
    (cut : AtCut program dummy world left early)
    (receipt : AcceptedReceipt (Memory := M) program world left early)
    (words : List NativeFieldRepresentation.GoldWord)
    (certificate : PublicInputSubsetFit program world dummy early left cut receipt.origin receipt.size receipt.quota words)
    (bits : NativeGoldBlockCode.logSize left.parameters.code = 5)
    (messages : left.parameters.code.messageBlocks.val = 8)
    (enough : 8 ≤ (Finset.univ.image (NativeFinalColumnOverlapLifetime.nativeDraw early world)).card)
    (separated : ¬ NativeGoldSingleCandidateSeparation.matrixBad left receipt.origin.primitive
      (NativeFinalNoNearbyColumns.recovered dummy left cut.decoded cut.source)
      (SingleOpeningConcreteColumnFamily.source dummy left cut.decoded cut.source)
      (SingleOpeningRecoveredMatrix.random left receipt.receipt.state))
    (contained : ∀ index, Fin.cast receipt.size.symm (NativeFinalColumnOverlapLifetime.nativeDraw early world index) ∈
      NativeFinalNoNearbyColumns.nativeHits dummy left receipt.origin.primitive
        cut.decoded cut.source receipt.receipt.state) :
    let parameters := left.parameters
    let back := parameters.numVariables.val - parameters.leftVariables.val
    ∃ (coeff : NativeFinalNoNearbyColumns.Coefficients left)
      (length : parameters.code.messageLength.val = 2^back)
      (shape : parameters.numVariables.val = parameters.leftVariables.val + back),
      NativeFinalNoNearbyColumns.nativeHits dummy left receipt.origin.primitive
        cut.decoded cut.source receipt.receipt.state =
        NativeFinalNoNearbyColumns.fitting left receipt.origin.primitive
          (NativeFinalNoNearbyColumns.recovered dummy left cut.decoded cut.source)
          (SingleOpeningConcreteColumnFamily.source dummy left cut.decoded cut.source) coeff ∧
      (let domain := GoldCommonSourceTable.domain parameters receipt.origin.primitive
       let table := RectangularMatrixResponse.extractTable domain receipt.origin.capacity
         (fun position row => BlockEncoder.encode domain (coeff row) position)
       QueryReindex.source shape (QueryRectangularNativeMeaning.source parameters back length table)) =
        (fun cell => NativeGoldPackedMeaning.value ⟨parameters.numVariables.val, parameters.width.val, words⟩
          (FlatMatrixFold.index parameters.numVariables.val cell).val) := by
  obtain ⟨publicCoeff, length, shape, publicFits, publicTable⟩ := certificate.fits_native_draw bits
  let known := NativeFinalNoNearbyColumns.recovered dummy left cut.decoded cut.source
  let raw := SingleOpeningConcreteColumnFamily.source dummy left cut.decoded cut.source
  let draw := fun index => Fin.cast receipt.size.symm (NativeFinalColumnOverlapLifetime.nativeDraw early world index)
  let hits := NativeFinalNoNearbyColumns.nativeHits dummy left receipt.origin.primitive
    cut.decoded cut.source receipt.receipt.state
  have drawEnough : 8 ≤ (Finset.univ.image draw).card := by
    change 8 ≤ (Finset.univ.image ((Fin.cast receipt.size.symm) ∘
      NativeFinalColumnOverlapLifetime.nativeDraw early world)).card
    rw [← Finset.image_image, Finset.card_image_of_injective _ (Fin.cast_injective _)]
    exact enough
  have subset : Finset.univ.image draw ⊆ hits := by
    intro position member
    obtain ⟨index, _, rfl⟩ := Finset.mem_image.mp member
    exact contained index
  have count : left.parameters.code.messageBlocks.val ≤ hits.card := by
    rw [messages]
    exact drawEnough.trans (Finset.card_le_card subset)
  obtain ⟨selected, exactFit⟩ := NativeFinalNoNearbyColumns.matching_fits left receipt.origin.primitive known raw
    (SingleOpeningRecoveredMatrix.random left receipt.receipt.state) _ separated count
  let chosen := ResponseCoefficients.sourceCandidate (GoldCommonSourceTable.domain left.parameters receipt.origin.primitive)
    known raw selected
  change hits = NativeFinalNoNearbyColumns.fitting left receipt.origin.primitive known raw chosen at exactFit
  have chosenFits : ∀ index, draw index ∈ NativeFinalNoNearbyColumns.fitting left receipt.origin.primitive known raw chosen :=
    fun index => exactFit ▸ contained index
  have equal := frozen_fit_unique_of_draw left receipt.origin known raw chosen publicCoeff messages draw
    drawEnough chosenFits publicFits
  rw [equal] at exactFit
  exact ⟨publicCoeff, length, shape, exactFit, publicTable⟩

/-- Reindexing the rectangular table into the native cube retains every entry. -/
theorem native_rectangular_source_injective (left : Context) (back : ℕ)
    (length : left.parameters.code.messageLength.val = 2^back)
    (shape : left.parameters.numVariables.val = left.parameters.leftVariables.val + back) :
    Function.Injective (fun table => QueryReindex.source shape
      (QueryRectangularNativeMeaning.source left.parameters back length table)) := by
  intro first second equal
  funext row column lane
  let suffix : Fin (2^back) := Fin.cast length column
  let address : Fin (2^(left.parameters.leftVariables.val + back)) :=
    ⟨row.val + 2^left.parameters.leftVariables.val * suffix.val, by
      rw [pow_add]
      have rowBound := row.isLt
      have columnBound := suffix.isLt
      calc
        row.val + 2^left.parameters.leftVariables.val * suffix.val <
            2^left.parameters.leftVariables.val * (suffix.val + 1) := by
          rw [Nat.mul_succ]
          omega
        _ ≤ _ := Nat.mul_le_mul_left _ columnBound⟩
  let cell := (FlatMatrixFold.index (left.parameters.leftVariables.val + back)).symm address
  have atCell := congrFun (congrFun equal (shape.symm ▸ cell)) lane
  have inverse {n m : ℕ} (eq : n = m) (value : MatrixFold.Cube m) :
      eq ▸ (eq.symm ▸ value) = value := by
    subst n
    rfl
  have castCell := inverse shape cell
  change QueryRectangularNativeMeaning.source left.parameters back length first (shape ▸ (shape.symm ▸ cell)) lane =
    QueryRectangularNativeMeaning.source left.parameters back length second (shape ▸ (shape.symm ▸ cell)) lane at atCell
  rw [castCell] at atCell
  simp only [QueryRectangularNativeMeaning.source, SubclaimSourceLayout.source, cell, Equiv.apply_symm_apply] at atCell
  change SubclaimSourceLayout.lookup (fun a b => first a (Fin.cast length.symm b))
      (row.val + 2^left.parameters.leftVariables.val * suffix.val) lane =
    SubclaimSourceLayout.lookup (fun a b => second a (Fin.cast length.symm b))
      (row.val + 2^left.parameters.leftVariables.val * suffix.val) lane at atCell
  rw [SubclaimSourceLayout.lookup_join, SubclaimSourceLayout.lookup_join] at atCell
  have roundTrip : Fin.cast length.symm suffix = column := Fin.ext rfl
  simpa only [roundTrip] using atCell

/-- At full row capacity, the coefficient table is fixed by its extracted cube. -/
theorem native_full_capacity_coefficients_injective (left : Context)
    (origin : CacheBackedSingleOpening.Origin left) (back : ℕ)
    (length : left.parameters.code.messageLength.val = 2^back)
    (shape : left.parameters.numVariables.val = left.parameters.leftVariables.val + back)
    (full : left.parameters.code.messageLength.val =
      left.parameters.code.messageBlocks.val * left.parameters.code.blockWidth.val)
    (enough : left.parameters.code.messageBlocks.val ≤ 2^NativeGoldBlockCode.logSize left.parameters.code) :
    let domain := GoldCommonSourceTable.domain left.parameters origin.primitive
    Function.Injective (fun coeff : NativeFinalNoNearbyColumns.Coefficients left =>
      QueryReindex.source shape (QueryRectangularNativeMeaning.source left.parameters back length
        (RectangularMatrixResponse.extractTable domain origin.capacity
          (fun position row => BlockEncoder.encode domain (coeff row) position)))) := by
  intro domain first second equal
  have tables := native_rectangular_source_injective left back length shape equal
  have domainEnough : left.parameters.code.messageBlocks.val ≤
      Fintype.card (Fin (2^NativeGoldBlockCode.logSize left.parameters.code)) := by simpa using enough
  funext row block lane
  let pair := (block, lane)
  let address : Fin left.parameters.code.messageLength.val :=
    Fin.cast full.symm (finProdFinEquiv pair)
  have atAddress := congrFun (congrFun (congrFun tables row.1) address) row.2
  simp only [RectangularMatrixResponse.extractTable, ResponseCoefficients.decode_encode domain domainEnough] at atAddress
  have roundTrip : finProdFinEquiv.symm (Fin.cast full address) = pair := by
    simp [address]
  have recoverFirst : RowLayout.recover origin.capacity (first row) address = first row block lane := by
    unfold RowLayout.recover
    change first row (finProdFinEquiv.symm (Fin.cast full address)).1
      (finProdFinEquiv.symm (Fin.cast full address)).2 = _
    rw [roundTrip]
  have recoverSecond : RowLayout.recover origin.capacity (second row) address = second row block lane := by
    unfold RowLayout.recover
    change second row (finProdFinEquiv.symm (Fin.cast full address)).1
      (finProdFinEquiv.symm (Fin.cast full address)).2 = _
    rw [roundTrip]
  exact recoverFirst.symm.trans (atAddress.trans recoverSecond)

/-- A coefficient table fitting the later receipt determines that receipt's
claim through its own extracted cube. -/
theorem public_fold_of_fitting_coefficients {A M : Type}
    {program : Program A} {world : World} {dummy : Digest} {key : Input} {pcs : Context}
    (cut : AtCut program dummy world pcs key)
    (receipt : AcceptedReceipt (Memory := M) program world pcs key)
    (view : SingleOpeningRectangularAcceptance.View dummy pcs world receipt.work
      (run program world).run.2 receipt.origin)
    (coeff : NativeFinalNoNearbyColumns.Coefficients pcs)
    (words : List NativeFieldRepresentation.GoldWord)
    (fits : ∀ i, view.draw i ∈ NativeFinalNoNearbyColumns.fitting pcs receipt.origin.primitive
      (NativeFinalNoNearbyColumns.recovered dummy pcs cut.decoded cut.source)
      (SingleOpeningConcreteColumnFamily.source dummy pcs cut.decoded cut.source) coeff)
    (enough : pcs.parameters.code.messageBlocks.val ≤ (Finset.univ.image view.draw).card) :
    let parameters := pcs.parameters
    let back := parameters.numVariables.val - parameters.leftVariables.val
    let geometry := SingleOpeningExtractedTableMeaning.prepared_dimensions pcs world receipt.work view.prepared
    let domain := GoldCommonSourceTable.domain parameters receipt.origin.primitive
    let table := RectangularMatrixResponse.extractTable domain receipt.origin.capacity
      (fun position row => BlockEncoder.encode domain (coeff row) position)
    QueryReindex.source geometry.1 (QueryRectangularNativeMeaning.source parameters back geometry.2 table) =
      (fun cell => NativeGoldPackedMeaning.value ⟨parameters.numVariables.val, parameters.width.val, words⟩
        (FlatMatrixFold.index parameters.numVariables.val cell).val) →
    PublicFold pcs words := by
  intro parameters back geometry domain table publicTable
  let fitting := NativeFinalNoNearbyColumns.fitting pcs receipt.origin.primitive
    (NativeFinalNoNearbyColumns.recovered dummy pcs cut.decoded cut.source)
    (SingleOpeningConcreteColumnFamily.source dummy pcs cut.decoded cut.source) coeff
  have subset : Finset.univ.image view.draw ⊆ fitting := by
    intro position contained
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp contained
    exact fits i
  have covered : pcs.parameters.code.messageBlocks.val ≤ (fitting ∩ Finset.univ.image view.draw).card := by
    rwa [Finset.inter_eq_right.mpr subset]
  obtain ⟨viewContext, viewLog⟩ := NativeFinalNoNearbyColumns.view_snapshot cut receipt view
  have sameRaw := SingleOpeningSelectedWord.prepared_word dummy view.context pcs world receipt.work
    view.prepared receipt.origin view.log
  rw [viewContext, viewLog, ← cut.rootAt] at sameRaw
  have claim := NativeGoldSingleCandidateSeparation.claim_eq_of_fitting_draws view fitting coeff
    (fun position member row => by
      rw [viewContext, viewLog, sameRaw]
      exact ((NativeFinalNoNearbyColumns.mem_fitting pcs receipt.origin.primitive _ _ coeff position).mp member).2 row)
    covered
  obtain ⟨actual, read⟩ := QueryNativeInterpretationComplete.prepared pcs world receipt.work view.prepared
  refine ⟨actual, read, ?_⟩
  have folded := QueryRectangularNativeMeaning.fold_source_arity parameters pcs.query back actual read
    geometry.2 geometry.1 table
  rw [SingleOpeningFixedResponseData.left_native pcs world receipt.work view.prepared,
    SingleOpeningFixedResponseData.right_native pcs world receipt.work view.prepared] at folded
  rw [← NativeGoldSingleSourceMeaning.claimed_words pcs world receipt.work view.prepared, ← publicTable, folded]
  exact congrArg List.ofFn claim

/-- The literal earlier key has a public-input fit with the stated full support. -/
def PublicMatchingSupportAt {A : Type} (program : Program A) (world : World)
    (dummy : Digest) (early : Input) (words : List NativeFieldRepresentation.GoldWord)
    (support : Finset ℕ) : Prop :=
  ∃ (left : Context) (cut : AtCut program dummy world left early)
    (origin : CacheBackedSingleOpening.Origin left),
    let parameters := left.parameters
    let back := parameters.numVariables.val - parameters.leftVariables.val
    ∃ (coeff : NativeFinalNoNearbyColumns.Coefficients left)
      (length : parameters.code.messageLength.val = 2^back)
      (shape : parameters.numVariables.val = parameters.leftVariables.val + back),
      (NativeFinalNoNearbyColumns.fitting left origin.primitive
        (NativeFinalNoNearbyColumns.recovered dummy left cut.decoded cut.source)
        (SingleOpeningConcreteColumnFamily.source dummy left cut.decoded cut.source) coeff).image Fin.val = support ∧
      (let domain := GoldCommonSourceTable.domain parameters origin.primitive
       let table := RectangularMatrixResponse.extractTable domain origin.capacity
         (fun position row => BlockEncoder.encode domain (coeff row) position)
       QueryReindex.source shape (QueryRectangularNativeMeaning.source parameters back length table)) =
        (fun cell => NativeGoldPackedMeaning.value ⟨parameters.numVariables.val, parameters.width.val, words⟩
          (FlatMatrixFold.index parameters.numVariables.val cell).val)

/-- The literal later key has a fitting table that differs from the public cube. -/
def NonpublicMatchingSupportAt {A : Type} (program : Program A) (world : World)
    (dummy : Digest) (key : Input) (words : List NativeFieldRepresentation.GoldWord)
    (support : Finset ℕ) : Prop :=
  ∃ (pcs : Context) (cut : AtCut program dummy world pcs key)
    (origin : CacheBackedSingleOpening.Origin pcs),
    let parameters := pcs.parameters
    let back := parameters.numVariables.val - parameters.leftVariables.val
    ∃ (coeff : NativeFinalNoNearbyColumns.Coefficients pcs)
      (length : parameters.code.messageLength.val = 2^back)
      (shape : parameters.numVariables.val = parameters.leftVariables.val + back),
      (NativeFinalNoNearbyColumns.fitting pcs origin.primitive
        (NativeFinalNoNearbyColumns.recovered dummy pcs cut.decoded cut.source)
        (SingleOpeningConcreteColumnFamily.source dummy pcs cut.decoded cut.source) coeff).image Fin.val = support ∧
      (let domain := GoldCommonSourceTable.domain parameters origin.primitive
       let table := RectangularMatrixResponse.extractTable domain origin.capacity
         (fun position row => BlockEncoder.encode domain (coeff row) position)
       QueryReindex.source shape (QueryRectangularNativeMeaning.source parameters back length table)) ≠
        (fun cell => NativeGoldPackedMeaning.value ⟨parameters.numVariables.val, parameters.width.val, words⟩
          (FlatMatrixFold.index parameters.numVariables.val cell).val)

/-- When a checked later claim is wrong, its full separated matching support
comes from a nonpublic table, with the existing matrix and root exceptions. -/
theorem nonpublic_matching_support_of_wrong_fold {A M : Type}
    {program : Program A} {world : World} {dummy : Digest} {key : Input} {pcs : Context}
    (cut : AtCut program dummy world pcs key)
    (receipt : AcceptedReceipt (Memory := M) program world pcs key)
    (words : List NativeFieldRepresentation.GoldWord)
    (wrong : ¬ PublicFold pcs words)
    (messages : pcs.parameters.code.messageBlocks.val = 8)
    (enough : 8 ≤ (Finset.univ.image (NativeFinalColumnOverlapLifetime.nativeDraw key world)).card)
    (safe : ¬ CheckpointAvailability.Disagreement NativeGoldColumnAuthentication.encoding dummy
      NativeMerkleShapeFamily.shape (NativeGoldBatchFamilyAvailability.reconstructed dummy (run program world).run.2)) :
    NonpublicMatchingSupportAt program world dummy key words
      ((NativeFinalNoNearbyColumns.nativeHits dummy pcs receipt.origin.primitive
        cut.decoded cut.source receipt.receipt.state).image Fin.val) ∨
    NativeFinalMatrixSeparation.Failure dummy pcs receipt.origin.primitive program world ∨
    NativeRootFamilyLifetime.Bad dummy (run program world).run.2 := by
  rcases NativeFinalMatrixSeparation.separated_view_or_failure cut receipt with matrix | family | ⟨view, separated⟩
  · exact Or.inr (Or.inl matrix)
  · exact Or.inr (Or.inr family)
  obtain ⟨contextAt, logAt⟩ := NativeFinalNoNearbyColumns.view_snapshot cut receipt view
  rw [SingleOpeningSelectedWord.prepared_word dummy view.context pcs world receipt.work view.prepared receipt.origin view.log,
    SingleOpeningRecoveredMatrix.prepared_random receipt.receipt view.prepared, contextAt, logAt,
    ← cut.rootAt] at separated
  have bits : NativeGoldBlockCode.logSize pcs.parameters.code = 5 := by
    unfold NativeGoldBlockCode.logSize
    rw [receipt.domain]
    decide +kernel
  have typedEnough : pcs.parameters.code.messageBlocks.val ≤ (Finset.univ.image view.draw).card := by
    rw [messages, view_support receipt view bits]
    exact enough
  let known := NativeFinalNoNearbyColumns.recovered dummy pcs cut.decoded cut.source
  let raw := SingleOpeningConcreteColumnFamily.source dummy pcs cut.decoded cut.source
  let hits := NativeFinalNoNearbyColumns.nativeHits dummy pcs receipt.origin.primitive
    cut.decoded cut.source receipt.receipt.state
  have contained := NativeFinalNoNearbyColumns.view_draws_matching cut receipt view safe
  have sub : Finset.univ.image view.draw ⊆ hits := by
    intro position member
    obtain ⟨index, _, rfl⟩ := Finset.mem_image.mp member
    exact contained index
  have hitEnough := typedEnough.trans (Finset.card_le_card sub)
  obtain ⟨selected, sameSupport⟩ := NativeFinalNoNearbyColumns.matching_fits pcs receipt.origin.primitive
    known raw (SingleOpeningRecoveredMatrix.random pcs receipt.receipt.state) _ separated hitEnough
  let coeff := ResponseCoefficients.sourceCandidate
    (GoldCommonSourceTable.domain pcs.parameters receipt.origin.primitive) known raw selected
  change hits = NativeFinalNoNearbyColumns.fitting pcs receipt.origin.primitive known raw coeff at sameSupport
  have fits : ∀ index, view.draw index ∈ NativeFinalNoNearbyColumns.fitting pcs receipt.origin.primitive known raw coeff :=
    fun index => sameSupport ▸ contained index
  let geometry := SingleOpeningExtractedTableMeaning.prepared_dimensions pcs world receipt.work view.prepared
  exact Or.inl ⟨pcs, cut, receipt.origin, coeff, geometry.2, geometry.1,
    congrArg (Finset.image Fin.val) sameSupport.symm,
    fun equal => wrong (public_fold_of_fitting_coefficients cut receipt view coeff words fits typedEnough equal)⟩

/-- The earlier native receipt alone supplies its public-reference subset fit,
up to the existing matrix, root-family and compression-erasure events. -/
theorem native_known_input_subset_reference {A Memory LeftMemory : Type} {P : Prop}
    (program : Program A) (world : World) (ctx : NativeGoldKeySwitchProgram.Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (reached : NativeGoldKeySwitchProgram.Reached Memory)
    (result : NativeGoldKeySwitchExtraction.Outcome Memory)
    (computed : (run (NativeGoldKeySwitchProgram.program ctx single batch memory) world).run.1 = .verification reached result)
    (observed : (run (NativeGoldKeySwitchProgram.program ctx single batch memory) world).run.2.Sublist (run program world).run.2)
    (framed : NativeTranscriptFraming.Framed ctx.front.parent)
    (accumulator : ctx.front.input.accumulator.val.length ≤ 2048) (output : ctx.front.input.outputA.val.length ≤ 728)
    (positive : (ctx.front.input.parameters 3).width.val ≠ 0)
    (receipt : NativeGoldRelationOpenings.Receipt Memory) (member : receipt ∈ reached.product.front.input.receipts)
    (dummy : Digest) (allocated : Context) (allocatedOrigin : CacheBackedSingleOpening.Origin allocated)
    (early : Input)
    (first : AtCut program dummy world (receipt.call.context ctx.front.tables ctx.front.fieldFuel receipt.before) early)
    (leftReceipt : AcceptedReceipt (Memory := LeftMemory) program world
      (receipt.call.context ctx.front.tables ctx.front.fieldFuel receipt.before) early)
    (fixed : receipt.call.source.parameters = allocated.parameters)
    (messages : allocated.parameters.code.messageBlocks.val = 8)
    (drawEnough : 8 ≤ (Finset.univ.image (NativeFinalColumnOverlapLifetime.nativeDraw early world)).card)
    (safe : ¬ CheckpointAvailability.Disagreement NativeGoldColumnAuthentication.encoding dummy
      NativeMerkleShapeFamily.shape (NativeGoldBatchFamilyAvailability.reconstructed dummy (run program world).run.2))
    (coverage : ¬ ProgramReceiptCoverage.Bad program world) (collision : ¬ ProgramReceiptCollision.Bad program world)
    (certify :
      let left := receipt.call.context ctx.front.tables ctx.front.fieldFuel receipt.before
      (¬ NativeGoldSingleCandidateSeparation.matrixBad left leftReceipt.origin.primitive
        (NativeFinalNoNearbyColumns.recovered dummy left first.decoded first.source)
        (SingleOpeningConcreteColumnFamily.source dummy left first.decoded first.source)
        (SingleOpeningRecoveredMatrix.random left leftReceipt.receipt.state)) →
      (∀ index, Fin.cast leftReceipt.size.symm (NativeFinalColumnOverlapLifetime.nativeDraw early world index) ∈
        NativeFinalNoNearbyColumns.nativeHits dummy left leftReceipt.origin.primitive
          first.decoded first.source leftReceipt.receipt.state) →
      ∀ (work : NativeGoldPcsWorkers.Prepared)
        (view : SingleOpeningRectangularAcceptance.View dummy left world work (run program world).run.2 leftReceipt.origin)
        (index : Subset left.parameters),
        view.context = first.decoded.field.data.context →
        view.log = first.source →
        NativeFinalColumnOverlapLifetime.nativeDraw early world =
          (fun i => Fin.cast leftReceipt.size (view.draw (Fin.cast leftReceipt.quota.symm i))) →
        (∀ i row, NativeGoldKeySwitchInputNearDecoder.subsetWord left.parameters leftReceipt.origin.primitive
          dummy view.context left.root view.log index (view.draw i) row =
          GoldCommonSourceTable.word left.parameters dummy view.context left.root view.log (view.draw i) row) →
        (let geometry := SingleOpeningExtractedTableMeaning.prepared_dimensions left world work view.prepared
         NativeGoldKeySwitchInputCandidate.difference
          (subsetDecoder left.parameters leftReceipt.origin.primitive leftReceipt.origin.capacity dummy
            left.parameters.numVariables.val (left.parameters.numVariables.val - left.parameters.leftVariables.val)
            geometry.2 geometry.1 index) view.context left.root (run program world).run.2
          reached.product.front.table.values = 0) → P) :
    P ∨ NativeFinalMatrixSeparation.Failure dummy allocated allocatedOrigin.primitive program world ∨
      NativeRootFamilyLifetime.Bad dummy (run program world).run.2 ∨
      SubsetErasure (Memory := Memory) program world dummy allocated allocatedOrigin := by
  let front := reached.product.front
  let input := NativeGoldKeySwitchPrefix.inputContext ctx.front front.bound front.table
  let left := openingContext input receipt
  rcases NativeFinalMatrixSeparation.separated_view_or_failure first leftReceipt with failure | family | ⟨a, separated⟩
  · exact Or.inr (Or.inl ((NativeFinalMatrixSeparation.failure_congr program world dummy left allocated fixed
      leftReceipt.origin.primitive allocatedOrigin.primitive).mp failure))
  · exact Or.inr (Or.inr (Or.inl family))
  have bits : NativeGoldBlockCode.logSize left.parameters.code = 5 := by
    unfold NativeGoldBlockCode.logSize
    rw [show left.parameters.code.blocks.val = 32 from leftReceipt.domain]
    decide +kernel
  obtain ⟨viewContext, viewLog⟩ := NativeFinalNoNearbyColumns.view_snapshot first leftReceipt a
  have drawAt := view_raw_draw leftReceipt a bits
  have nativeSeparated := separated
  rw [SingleOpeningSelectedWord.prepared_word dummy a.context
      (receipt.call.context ctx.front.tables ctx.front.fieldFuel receipt.before) world
      leftReceipt.work a.prepared leftReceipt.origin a.log,
    SingleOpeningRecoveredMatrix.prepared_random leftReceipt.receipt a.prepared,
    viewContext, viewLog, ← first.rootAt] at nativeSeparated
  have contained (index : Fin 128) :
      Fin.cast leftReceipt.size.symm (NativeFinalColumnOverlapLifetime.nativeDraw early world index) ∈
        NativeFinalNoNearbyColumns.nativeHits dummy left leftReceipt.origin.primitive
          first.decoded first.source leftReceipt.receipt.state := by
    have atIndex := congrFun drawAt index
    have same : Fin.cast leftReceipt.size.symm (NativeFinalColumnOverlapLifetime.nativeDraw early world index) =
        a.draw (Fin.cast leftReceipt.quota.symm index) :=
      Fin.ext (congrArg (fun position : Fin 32 => position.val) atIndex)
    rw [same]
    exact NativeFinalNoNearbyColumns.view_draws_matching first leftReceipt a safe _
  have count : left.parameters.code.messageBlocks.val = 8 := by
    change receipt.call.source.parameters.code.messageBlocks.val = 8
    rw [fixed, messages]
  have enough : left.parameters.code.messageBlocks.val ≤ (Finset.univ.image a.draw).card :=
    count.symm ▸ drawEnough.trans_eq (view_support leftReceipt a bits).symm
  obtain ⟨inputRun, inputLog, tableBuilt, source, query, evaluated, checked⟩ :=
    NativeFinalNearbySubset.native_known_input program world ctx single batch memory reached result computed observed receipt member
  have native := NativeGoldKeySwitchProgram.program_origin ctx single batch memory world reached result computed
  have origin := NativeGoldKeySwitchPrefix.program_origin ctx.front single batch memory world front reached.product.ntt
    reached.product.context _ native.front
  have inputFramed : NativeTranscriptFraming.Framed input.parent :=
    NativeTranscriptFraming.of_extension framed (NativeGoldKeySwitchBindingFrames.binding ctx.front.parent ctx.front.input
      world front.bound origin.bound accumulator output)
  have tableFacts := NativeGoldKeySwitchTables.input_spec ctx.front.input front.table origin.table
  have accumulatorLength := tableFacts.1
  have tableSize : input.table.values.length ≤ 2048 := by
    change front.table.values.length ≤ 2048
    rw [tableFacts.2.1, List.length_append, List.length_map, List.length_take]
    omega
  have acceptedLog := NativeGoldKeySwitchInputRadixQuote.known_input_log program ctx single batch memory world reached result
    computed observed receipt member
  have accepted : SingleOpeningAvailability.Accepted world (run program world).run.2 left single input.workerFuel
      receipt.memory receipt.work :=
    ⟨leftReceipt.accepted.1, receipt.completion, receipt.after, checked.1, checked.2, acceptedLog.2⟩
  have prepared := (NativeGoldPcsProgram.completed_origin left single input.workerFuel receipt.memory world
    receipt.work receipt.completion checked.1).prepared
  let leftOrigin := leftReceipt.origin
  generalize leftReceipt.work = actualWork at a separated enough viewContext viewLog drawAt
  have same : actualWork = receipt.work := NativeGoldPcsWorkers.Outcome.prepared.inj (a.prepared.symm.trans prepared)
  subst actualWork
  rcases known_input_decoder_or_erasure program input single memory world front.work front.input receipt inputRun inputLog
    inputFramed tableSize tableBuilt positive source query evaluated dummy leftOrigin a accepted enough
    (fun index fits equal => certify nativeSeparated contained receipt.work a index viewContext viewLog drawAt fits equal) separated safe coverage collision with success | erasure
  · exact Or.inl success
  · exact Or.inr (Or.inr (Or.inr ((subset_erasure_congr program world dummy left allocated fixed
      leftOrigin allocatedOrigin).mp erasure)))

/-- The native overlap branch uses the original known-input receipt and
both exact oracle draws. Its matrix and subset events use the allocated role. -/
theorem native_shared_candidate {A Memory LeftMemory RightMemory : Type} (program : Program A) (world : World)
    (ctx : NativeGoldKeySwitchProgram.Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (reached : NativeGoldKeySwitchProgram.Reached Memory)
    (result : NativeGoldKeySwitchExtraction.Outcome Memory)
    (computed : (run (NativeGoldKeySwitchProgram.program ctx single batch memory) world).run.1 = .verification reached result)
    (observed : (run (NativeGoldKeySwitchProgram.program ctx single batch memory) world).run.2.Sublist (run program world).run.2)
    (framed : NativeTranscriptFraming.Framed ctx.front.parent)
    (accumulator : ctx.front.input.accumulator.val.length ≤ 2048) (output : ctx.front.input.outputA.val.length ≤ 728)
    (positive : (ctx.front.input.parameters 3).width.val ≠ 0)
    (receipt : NativeGoldRelationOpenings.Receipt Memory) (member : receipt ∈ reached.product.front.input.receipts)
    (dummy : Digest) (allocated : Context) (allocatedOrigin : CacheBackedSingleOpening.Origin allocated)
    (early late : Input) (right : Context)
    (first : AtCut program dummy world (receipt.call.context ctx.front.tables ctx.front.fieldFuel receipt.before) early)
    (leftReceipt : AcceptedReceipt (Memory := LeftMemory) program world
      (receipt.call.context ctx.front.tables ctx.front.fieldFuel receipt.before) early)
    (second : AtCut program dummy world right late)
    (rightReceipt : AcceptedReceipt (Memory := RightMemory) program world right late)
    (parameters : receipt.call.source.parameters = right.parameters)
    (root : receipt.call.source.root = right.root)
    (fixed : receipt.call.source.parameters = allocated.parameters)
    (messages : allocated.parameters.code.messageBlocks.val = 8)
    (joint : (8 ≤ (Finset.univ.image (NativeFinalColumnOverlapLifetime.nativeDraw early world) ∩
      Finset.univ.image (NativeFinalColumnOverlapLifetime.nativeDraw late world)).card) ∨
      (8 ≤ (Finset.univ.image (NativeFinalColumnOverlapLifetime.nativeDraw early world)).card ∧
        8 ≤ (Finset.univ.image (NativeFinalColumnOverlapLifetime.nativeDraw late world)).card ∧
        HEq (NativeFinalNoNearbyColumns.nativeHits dummy _ leftReceipt.origin.primitive
          first.decoded first.source leftReceipt.receipt.state)
          (NativeFinalNoNearbyColumns.nativeHits dummy right rightReceipt.origin.primitive
            second.decoded second.source rightReceipt.receipt.state)))
    (safe : ¬ CheckpointAvailability.Disagreement NativeGoldColumnAuthentication.encoding dummy
      NativeMerkleShapeFamily.shape (NativeGoldBatchFamilyAvailability.reconstructed dummy (run program world).run.2))
    (coverage : ¬ ProgramReceiptCoverage.Bad program world) (collision : ¬ ProgramReceiptCollision.Bad program world) :
    PublicFold right reached.product.front.table.values ∨
      NativeFinalMatrixSeparation.Failure dummy allocated allocatedOrigin.primitive program world ∨
      NativeRootFamilyLifetime.Bad dummy (run program world).run.2 ∨
      SubsetErasure (Memory := Memory) program world dummy allocated allocatedOrigin := by
  let front := reached.product.front
  let input := NativeGoldKeySwitchPrefix.inputContext ctx.front front.bound front.table
  let left := openingContext input receipt
  rcases NativeFinalMatrixSeparation.separated_view_or_failure first leftReceipt with failure | family | ⟨a, separated⟩
  · exact Or.inr (Or.inl ((NativeFinalMatrixSeparation.failure_congr program world dummy left allocated fixed
      leftReceipt.origin.primitive allocatedOrigin.primitive).mp failure))
  · exact Or.inr (Or.inr (Or.inl family))
  rcases SingleOpeningRectangularAcceptance.accepted_view_or_bad dummy right world rightReceipt.work rightReceipt.origin
    (run program world).run.2 rightReceipt.choose rightReceipt.fuel rightReceipt.memory rightReceipt.accepted
    ((OracleProgram.run_replay program).truthful world) with views | family
  · obtain ⟨b⟩ := views
    have leftBits : NativeGoldBlockCode.logSize left.parameters.code = 5 := by
      unfold NativeGoldBlockCode.logSize
      rw [show left.parameters.code.blocks.val = 32 from leftReceipt.domain]
      decide +kernel
    have rightBits : NativeGoldBlockCode.logSize right.parameters.code = 5 := by
      unfold NativeGoldBlockCode.logSize
      rw [rightReceipt.domain]
      decide +kernel
    have leftMessages : left.parameters.code.messageBlocks.val = 8 := by
      change receipt.call.source.parameters.code.messageBlocks.val = 8
      rw [fixed, messages]
    have rightMessages : right.parameters.code.messageBlocks.val = 8 := by
      rw [← parameters, fixed, messages]
    have continuation :
        ∃ (_ : left.parameters.code.messageBlocks.val ≤ (Finset.univ.image a.draw).card),
        ∀ index : Subset left.parameters,
          (∀ i row, NativeGoldKeySwitchInputNearDecoder.subsetWord left.parameters leftReceipt.origin.primitive
            dummy a.context left.root a.log index (a.draw i) row =
            GoldCommonSourceTable.word left.parameters dummy a.context left.root a.log (a.draw i) row) →
          (let geom := SingleOpeningExtractedTableMeaning.prepared_dimensions left world leftReceipt.work a.prepared
           NativeGoldKeySwitchInputCandidate.difference
              (subsetDecoder left.parameters leftReceipt.origin.primitive leftReceipt.origin.capacity dummy
                left.parameters.numVariables.val (left.parameters.numVariables.val - left.parameters.leftVariables.val)
                geom.2 geom.1 index) a.context left.root (run program world).run.2 input.table.values = 0) →
          PublicFold right input.table.values := by
      rcases joint with overlap | ⟨firstSize, secondSize, same⟩
      · have typedOverlap : right.parameters.code.messageBlocks.val ≤
            (Finset.univ.image (fun i => Fin.cast (congrArg (fun r => 2^NativeGoldBlockCode.logSize r.code) parameters)
              (a.draw i)) ∩ Finset.univ.image b.draw).card := by
          rw [view_overlap leftReceipt rightReceipt a b parameters leftBits rightBits, rightMessages]
          exact overlap
        have rawEnough := overlap.trans (Finset.card_le_card Finset.inter_subset_left)
        have enough : left.parameters.code.messageBlocks.val ≤ (Finset.univ.image a.draw).card :=
          leftMessages.symm ▸ rawEnough.trans_eq (view_support leftReceipt a leftBits).symm
        exact ⟨enough, fun index fits equal =>
          public_fold_of_overlap a b parameters root index fits typedOverlap input.table.values equal⟩
      · have firstEnough := firstSize.trans_eq (view_support leftReceipt a leftBits).symm
        have secondEnough := secondSize.trans_eq (view_support rightReceipt b rightBits).symm
        have leftEnough : left.parameters.code.messageBlocks.val ≤ (Finset.univ.image a.draw).card :=
          leftMessages.symm ▸ firstEnough
        have rightEnough : right.parameters.code.messageBlocks.val ≤ (Finset.univ.image b.draw).card :=
          rightMessages.symm ▸ secondEnough
        obtain ⟨context, log⟩ := NativeFinalNoNearbyColumns.view_snapshot first leftReceipt a
        have nativeSeparation := separated
        rw [SingleOpeningSelectedWord.prepared_word dummy a.context (receipt.call.context ctx.front.tables ctx.front.fieldFuel receipt.before) world leftReceipt.work a.prepared leftReceipt.origin a.log,
          SingleOpeningRecoveredMatrix.prepared_random leftReceipt.receipt a.prepared, context, log, ← first.rootAt] at nativeSeparation
        exact ⟨leftEnough, fun index fits equal => public_fold_of_subset_claim a b parameters root index
          (same_hits_later_claim first second leftReceipt rightReceipt a b parameters root same nativeSeparation index fits
            leftEnough rightEnough safe) input.table.values equal⟩
    obtain ⟨enough, transfer⟩ := continuation
    obtain ⟨inputRun, inputLog, tableBuilt, source, query, evaluated, checked⟩ :=
      NativeFinalNearbySubset.native_known_input program world ctx single batch memory reached result computed observed receipt member
    have native := NativeGoldKeySwitchProgram.program_origin ctx single batch memory world reached result computed
    have origin := NativeGoldKeySwitchPrefix.program_origin ctx.front single batch memory world front reached.product.ntt
      reached.product.context _ native.front
    have inputFramed : NativeTranscriptFraming.Framed input.parent :=
      NativeTranscriptFraming.of_extension framed (NativeGoldKeySwitchBindingFrames.binding ctx.front.parent ctx.front.input
        world front.bound origin.bound accumulator output)
    have tableFacts := NativeGoldKeySwitchTables.input_spec ctx.front.input front.table origin.table
    have accumulatorLength := tableFacts.1
    have tableSize : input.table.values.length ≤ 2048 := by
      change front.table.values.length ≤ 2048
      rw [tableFacts.2.1, List.length_append, List.length_map, List.length_take]
      omega
    have acceptedLog := NativeGoldKeySwitchInputRadixQuote.known_input_log program ctx single batch memory world reached result
      computed observed receipt member
    have accepted : SingleOpeningAvailability.Accepted world (run program world).run.2 left single input.workerFuel
        receipt.memory receipt.work :=
      ⟨leftReceipt.accepted.1, receipt.completion, receipt.after, checked.1, checked.2, acceptedLog.2⟩
    have prepared := (NativeGoldPcsProgram.completed_origin left single input.workerFuel receipt.memory world
      receipt.work receipt.completion checked.1).prepared
    let leftOrigin := leftReceipt.origin
    generalize leftReceipt.work = actualWork at a separated enough transfer
    have same : actualWork = receipt.work := NativeGoldPcsWorkers.Outcome.prepared.inj (a.prepared.symm.trans prepared)
    subst actualWork
    rcases known_input_decoder_or_erasure program input single memory world front.work front.input receipt inputRun inputLog
      inputFramed tableSize tableBuilt positive source query evaluated dummy leftOrigin a accepted enough transfer
      separated safe coverage collision with success | erasure
    · exact Or.inl success
    · exact Or.inr (Or.inr (Or.inr ((subset_erasure_congr program world dummy left allocated fixed
        leftOrigin allocatedOrigin).mp erasure)))
  · exact Or.inr (Or.inr (Or.inl family))

def OriginalRadixClaim {Memory : Type} (ctx : NativeGoldKeySwitchProgram.Context)
    (reached : NativeGoldKeySwitchProgram.Reached Memory) : Prop :=
    let p := ctx.front.input.parameters 3
    let words := (ctx.front.input.accumulator.val.take ctx.front.input.key.config.n.val).map NativeGoldArithmetic.neg ++
      (ctx.front.input.accumulator.val.take ctx.front.input.key.config.n.val).map NativeGoldArithmetic.neg
    ∃ (value : NativeLookupRequestWire.Row)
      (query : PackedSumcheckSubclaim.Query Goldilocks p.width.val p.numVariables.val),
      ctx.front.input.proof.decomposition.linear.values.val[0]? = some value ∧
      query.toList = reached.radix.linearWork.compression.pairs.map (NativeGoldPackedMeaning.pairValue p.width.val) ∧
      value.val.map NativeFieldRepresentation.goldValue = List.ofFn
        (query.fold (fun cell => NativeGoldPackedMeaning.value ⟨p.numVariables.val, p.width.val, words⟩
          (FlatMatrixFold.index p.numVariables.val cell).val))

/-- The successful reconstruction fold is the first row in the original
radix proof, evaluated at the original ordered compression matrices. -/
theorem original_radix_claim {Memory : Type} (ctx : NativeGoldKeySwitchProgram.Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (reached : NativeGoldKeySwitchProgram.Reached Memory)
    (result : NativeGoldKeySwitchExtraction.Outcome Memory)
    (computed : (run (NativeGoldKeySwitchProgram.program ctx single batch memory) world).run.1 = .verification reached result)
    (receipt : NativeGoldRelationOpenings.Receipt Memory)
    (member : receipt ∈ reached.radix.linear.receipts) (ordinal : receipt.call.index = 0)
    (fold : PublicFold (receipt.call.context reached.context.runtime.tables reached.context.runtime.fieldFuel receipt.before)
      reached.product.front.table.values) :
    OriginalRadixClaim ctx reached := by
  have native := NativeGoldKeySwitchProgram.program_origin ctx single batch memory world reached result computed
  have radix := NativeGoldRadixProgram.program_origin reached.context single batch reached.product.progress.memory
    world reached.radix reached.lookup native.radix
  have initialized := NativeGoldRadixProgram.initialized reached.context single batch reached.product.progress.memory
    world reached.radix reached.lookup native.radix
  let linear := NativeGoldRadixProgram.linearContext reached.context reached.radix.assembly reached.radix.relations
  obtain ⟨source, value, query⟩ := NativeGoldLinearReceipts.member_data linear single reached.product.progress.memory
    world reached.radix.linearWork reached.radix.linear radix.2.2.2.1 receipt member
  rw [ordinal] at source value
  change reached.radix.assembly.linear.val[0]? = some receipt.call.source at source
  rw [initialized.2.2.1, List.getElem?_cons_zero] at source
  have nativeSource := NativeGoldKeySwitchProgram.radixContext_spec ctx reached.product reached.context native.context
  have parameters : receipt.call.source.parameters = ctx.front.input.parameters 3 :=
    (congrArg (fun s => s.parameters) (Option.some.inj source).symm).trans nativeSource.2.1
  change reached.context.proof.linear.values.val[0]? = some receipt.call.value at value
  rw [nativeSource.2.2.2.2.2.2.2] at value
  let front := reached.product.front
  have frontOrigin := NativeGoldKeySwitchPrefix.program_origin ctx.front single batch memory world front reached.product.ntt
    reached.product.context _ native.front
  have words := (NativeGoldKeySwitchTables.input_spec ctx.front.input front.table frontOrigin.table).2.1
  let OpeningFold (p : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored) : Prop :=
    ∃ actual : ExtensionQuery.Broadcast Goldilocks p.width.val p.numVariables.val,
      NativeGoldCoefficientsQuery.interpret p.width.val p.numVariables.val ⟨receipt.call.query.models, none⟩ = some actual ∧
      receipt.call.value.val.map NativeFieldRepresentation.goldValue = List.ofFn
        (actual.query.fold (fun cell => NativeGoldPackedMeaning.value
          ⟨p.numVariables.val, p.width.val, reached.product.front.table.values⟩ (FlatMatrixFold.index p.numVariables.val cell).val))
  have folded : OpeningFold receipt.call.source.parameters := fold
  obtain ⟨actual, read, evaluation⟩ := (congrArg OpeningFold parameters).mp folded
  let p := ctx.front.input.parameters 3
  have sampled := QueryRectangularNativeMeaning.interpreted_list p.width.val p.numVariables.val _ actual read
  rw [query] at sampled
  change reached.product.front.table.values = _ at words
  rw [words] at evaluation
  exact ⟨receipt.call.value, actual.query, value, sampled, evaluation⟩

def SparseFailure {A : Type} (program : Program A) (dummy : Digest) (world : World) : Prop :=
  ∃ position, NativeFinalColumnOverlapLifetime.firstReadPacketTest
    (fun packet key => NativeFinalSparseSource.test (NativeFinalSparseSource.selected dummy packet.2 key))
    (runPrefix position program world).run world

theorem sparse_of_cut {A : Type} {program : Program A} {dummy : Digest} {world : World} {ctx : Context} {key : Input}
    (cut : AtCut program dummy world ctx key) (sparse : (recovered dummy cut.decoded cut.source).card < 16) :
    SparseFailure program dummy world := by
  refine ⟨cut.read.position, ?_⟩
  simp only [NativeFinalColumnOverlapLifetime.firstReadPacketTest, cut.read.selected, Option.elim_some,
    cut.selected, NativeFinalSparseSource.test]
  exact ⟨Nat.le_of_lt_succ sparse, cut.inside⟩

/-- Sparse support at the first read of an actual known-input receipt. -/
def KnownInputSparseFailure {A Memory : Type} (program : Program A) (dummy : Digest) (world : World)
    (ctx : NativeGoldKeySwitchProgram.Context) (reached : NativeGoldKeySwitchProgram.Reached Memory) : Prop :=
  ∃ (left : Context) (key : Input) (cut : AtCut program dummy world left key),
    NativeFinalPairedAvailability.KnownInputRead ctx reached world key ∧
      (recovered dummy cut.decoded cut.source).card < 16

theorem KnownInputSparseFailure.failure {A Memory : Type} {program : Program A} {dummy : Digest}
    {world : World} {ctx : NativeGoldKeySwitchProgram.Context} {reached : NativeGoldKeySwitchProgram.Reached Memory}
    (failure : KnownInputSparseFailure program dummy world ctx reached) : SparseFailure program dummy world := by
  obtain ⟨_, _, cut, _, sparse⟩ := failure
  exact sparse_of_cut cut sparse

/-- An overlap witness retains the precise first read of the reconstruction opening. -/
def ReconstructionOverlap {A Memory : Type} (program : Program A) (dummy : Digest) (world : World)
    (reached : NativeGoldKeySwitchProgram.Reached Memory) (test : ℕ → Prop) : Prop :=
  ∃ (right : Context) (key : Input) (cut : AtCut program dummy world right key),
    NativeFinalPairedAvailability.ReconstructionOpening reached right ∧ test cut.read.position

/-- A confined-support test at one of the two actual PCS first reads. -/
def OpeningConfinedFailure {A Memory : Type} (program : Program A) (dummy : Digest) (world : World)
    (ctx : NativeGoldKeySwitchProgram.Context) (reached : NativeGoldKeySwitchProgram.Reached Memory)
    (allocated : Context) (primitive : GoldCommonSourceTable.Primitive allocated.parameters) : Prop :=
  (∃ (left : Context) (key : Input) (cut : AtCut program dummy world left key),
    NativeFinalPairedAvailability.KnownInputRead ctx reached world key ∧
      NativeFinalNoNearbyColumns.FailureAt dummy allocated primitive program world cut.read.position) ∨
  (∃ (right : Context) (key : Input) (cut : AtCut program dummy world right key),
    NativeFinalPairedAvailability.ReconstructionOpening reached right ∧
      (NativeFinalSparseSource.quote
        (NativeFirstIndexSelector.selectMarked NativeGoldKeySwitchInputAncestor.marker) key).isSome = true ∧
      NativeFinalNoNearbyColumns.FailureAt dummy allocated primitive program world cut.read.position)

theorem OpeningConfinedFailure.failure {A Memory : Type} {program : Program A} {dummy : Digest} {world : World}
    {ctx : NativeGoldKeySwitchProgram.Context} {reached : NativeGoldKeySwitchProgram.Reached Memory}
    {allocated : Context} {primitive : GoldCommonSourceTable.Primitive allocated.parameters}
    (failure : OpeningConfinedFailure program dummy world ctx reached allocated primitive) :
    NativeFinalNoNearbyColumns.Failure dummy allocated primitive program world := by
  rcases failure with ⟨_, _, _, _, hit⟩ | ⟨_, _, _, _, _, hit⟩
  · exact hit.failure
  · exact hit.failure

/-- The native final verifier routes every execution with a dense nearby
source to the exact public fold or to a bounded event. The remaining
branch records the source geometry for the other column arguments. -/
theorem verifier_cases_in_history_at_cut {A Memory : Type} (program : Program A) (ctx : NativeGoldPbsFinalMarker.Context Memory) (memory : Memory)
    (dummy : Digest) (world : World) (ready : NativeGoldPbsFinalMarker.Ready Memory)
    (reached : NativeGoldKeySwitchProgram.Reached Memory) (result : NativeGoldKeySwitchExtraction.Outcome Memory)
    (executed : (run (NativeGoldPbsFinalMarker.program ctx memory) world).run.1 = some (ready, .verification reached result))
    (history : (run (NativeGoldPbsFinalMarker.program ctx memory) world).run.2.Sublist (run program world).run.2)
    (small : NativeGoldPbsFinalMarker.RoleBounds ctx) (publicBounds : NativeGoldPbsFinalMarker.PublicBounds ctx)
    (domain : (NativeGoldPbsPrefixMarker.roles ctx.prefixContext.bundle 14).code.blocks.val = 32)
    (quota : ∀ index, (ctx.prefixContext.bundle.specification.roles index).queries.val = 128)
    (width : 3 ≤ (NativeGoldPbsPrefixMarker.roles ctx.prefixContext.bundle 14).width.val)
    (allocated : Context) (allocation : allocated.parameters = NativeGoldPbsPrefixMarker.roles ctx.prefixContext.bundle 14)
    (allocatedOrigin : CacheBackedSingleOpening.Origin allocated)
    (messages : allocated.parameters.code.messageBlocks.val = 8)
    (safe : ¬ CheckpointAvailability.Disagreement NativeGoldColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
      (NativeGoldBatchFamilyAvailability.reconstructed dummy (run program world).run.2))
    (coverage : ¬ ProgramReceiptCoverage.Bad program world)
    (collision : ¬ ProgramReceiptCollision.Bad program world) (retainOpeningKeys : Bool := false) :
    OriginalRadixClaim ready.context reached ∨
    NativeFinalFixedResponse.PairedFailure program dummy allocated world (fun early late right =>
      NativeFinalPairedAvailability.KnownInputRead ready.context reached world early ∧
      NativeFinalPairedAvailability.ReconstructionOpening reached right ∧
      (NativeFinalSparseSource.quote
        (NativeFirstIndexSelector.selectMarked NativeGoldKeySwitchInputAncestor.marker) late).isSome = true) ∨
    SubsetErasure (Memory := Memory) program world dummy allocated allocatedOrigin ∨
    (∃ position profile, SingleOpeningEarlyReceiptBound.event profile OracleProgramMachine.step
      (runPrefix position program world).run world) ∨
    KnownInputSparseFailure program dummy world ready.context reached ∨
    NativeFinalColumnCases.Thin program world ∨ ReconstructionOverlap program dummy world reached (NativeFinalColumnCases.LargeAt program world) ∨
    ReconstructionOverlap program dummy world reached (NativeFinalColumnCases.CoveredAt program dummy world) ∨ NativeFinalColumnCases.Backward program world ∨
    NativeFinalMatrixSeparation.Failure dummy allocated allocatedOrigin.primitive program world ∨
    NativeRootFamilyLifetime.Bad dummy (run program world).run.2 ∨
    OpeningConfinedFailure program dummy world ready.context reached allocated allocatedOrigin.primitive ∨
    ∃ (cut : NativeGoldKeySwitchInputRadixQuote.Cut program world) (left right : Context)
      (first : AtCut program dummy world left cut.earlier)
      (second : AtCut program dummy world right (NativePrequeryIndexLaw.requestInput cut.parent
        NativeGoldPcsColumns.label NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count))
      (receiptMemory rightMemory : Type) (receipt : AcceptedReceipt (Memory := receiptMemory) program world left cut.earlier)
      (rightReceipt : AcceptedReceipt (Memory := rightMemory) program world right
        (NativePrequeryIndexLaw.requestInput cut.parent NativeGoldPcsColumns.label
          NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count)),
      left.parameters = right.parameters ∧ left.root = right.root ∧ left.parameters = allocated.parameters ∧
      NativeFinalColumnOverlapLifetime.nativeDraw cut.earlier world = cut.firstDraw ∧
      NativeFirstIndexSelector.selectMarked NativeGoldKeySwitchInputAncestor.marker
        (NativePrequeryIndexLaw.requestInput cut.parent NativeGoldPcsColumns.label
          NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count) = some cut.earlier ∧
      (if retainOpeningKeys then
        NativeFinalPairedAvailability.KnownInput ready.context reached left ∧
        NativeFinalPairedAvailability.KnownInputRead ready.context reached world cut.earlier ∧
        NativeFinalPairedAvailability.ReconstructionOpeningRead reached world
          (NativePrequeryIndexLaw.requestInput cut.parent NativeGoldPcsColumns.label
            NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count) ∧
        NativeFinalPairedAvailability.SameSourceOpeningReads ready.context reached world cut.earlier
          (NativePrequeryIndexLaw.requestInput cut.parent NativeGoldPcsColumns.label
            NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count)
      else NativeFinalPairedAvailability.KnownInput ready.context reached left) ∧
      NativeFinalPairedAvailability.ReconstructionOpening reached right ∧
      first.read.position < cut.first.position ∧
      8 ≤ (Finset.univ.image cut.firstDraw).card ∧ 8 ≤ (Finset.univ.image cut.laterDraw).card ∧
      (Finset.univ.image cut.firstDraw ∩ Finset.univ.image cut.laterDraw).card < 8 ∧
      (Finset.univ.image cut.firstDraw).card ≤ 24 ∧
      8 ≤ ((NativeFinalSparseSource.known dummy second.decoded.field.data.context second.decoded.field.data.root second.source) \
        Finset.univ.image cut.firstDraw).card ∧
      25 ≤ (recovered dummy first.decoded first.source).card ∧
      (¬ ∃ reference, Near first receipt.origin receipt.size reference) ∧
      let a := NativeFinalNoNearbyColumns.nativeHits dummy left receipt.origin.primitive
        first.decoded first.source receipt.receipt.state
      let b := NativeFinalNoNearbyColumns.nativeHits dummy right rightReceipt.origin.primitive
        second.decoded second.source rightReceipt.receipt.state
      (16 ≤ a.card ∧ a.card ≤ 23) ∧ (16 ≤ b.card ∧ b.card ≤ 23) ∧ ¬ HEq a b ∧
      (if retainOpeningKeys then
        a.card + b.card ≤ 39 ∧ (a.image Fin.val ∩ b.image Fin.val).card ≤ 7 ∧
          a.card + b.card ≤ (NativeFinalNoNearbyColumns.recovered dummy left first.decoded first.source).card + 7 ∧
          NativeFinalNoNearbyColumns.OnlyTwoLargeFits left receipt.origin.primitive
              (NativeFinalNoNearbyColumns.recovered dummy left first.decoded first.source)
              (SingleOpeningConcreteColumnFamily.source dummy left first.decoded first.source)
              (a.image Fin.val) (b.image Fin.val) ∧
          PublicInputFitAt program world dummy cut.earlier reached.product.front.table.values ∧
          PublicMatchingSupportAt program world dummy cut.earlier reached.product.front.table.values (a.image Fin.val) ∧
          NonpublicMatchingSupportAt program world dummy
            (NativePrequeryIndexLaw.requestInput cut.parent NativeGoldPcsColumns.label
              NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count)
            reached.product.front.table.values (b.image Fin.val)
      else a.card + b.card ≤ 39) ∧
        NativeFinalNoNearbyColumns.Failure dummy allocated allocatedOrigin.primitive program world 19 := by
  have original := NativeGoldPbsFinalMarker.verification_origin ctx memory world ready reached result executed
  have facts := NativeGoldPbsFinalMarker.prepare_facts ctx memory world ready original.1 small publicBounds
  have role : ready.context.front.input.parameters 3 = NativeGoldPbsPrefixMarker.roles ctx.prefixContext.bundle 14 :=
    facts.2.2.2 3
  have positive : (ready.context.front.input.parameters 3).width.val ≠ 0 := by rw [role]; omega
  obtain ⟨frames, bytes, valid, _⟩ := facts.1
  have framed : NativeTranscriptFraming.Framed ready.context.front.parent := ⟨frames, bytes, valid⟩
  obtain ⟨cut, draw, marked, early | paired⟩ :=
    NativeFinalPairedAvailability.verifier_pair_with_opening_keys_in_history program ctx memory dummy world ready reached result executed history small publicBounds
      domain quota width safe
  · exact Or.inr (Or.inr (Or.inr (Or.inl early)))
  · obtain ⟨left, right, first, second, parameters, root, known, ⟨later, laterMember, laterIndex, rfl⟩, knownRead, laterRead, sharedReads⟩ := paired
    obtain ⟨leftMemory, ⟨leftReceipt⟩⟩ := first.acceptance
    obtain ⟨knownReceipt, knownMember, rfl, leftParams⟩ := known
    have fixed := leftParams.trans (role.trans allocation.symm)
    have count : knownReceipt.call.source.parameters.code.messageBlocks.val = 8 := by
      change (knownReceipt.call.context ready.context.front.tables ready.context.front.fieldFuel knownReceipt.before).parameters.code.messageBlocks.val = 8
      rw [fixed]
      exact messages
    by_cases dense : 16 ≤ (recovered dummy first.decoded first.source).card
    · by_cases near : ∃ reference, Near first leftReceipt.origin leftReceipt.size reference
      · obtain ⟨reference, near⟩ := near
        obtain ⟨rightMemory, ⟨rightReceipt⟩⟩ := second.acceptance
        rcases native_nearby program world ready.context ctx.prefixContext.single ctx.prefixContext.batch ready.memory reached result
          original.2.1 (original.2.2.trans history) framed facts.2.1.le facts.2.2.1.le positive knownReceipt knownMember dummy allocated _ _ _
          first second leftReceipt rightReceipt parameters root fixed count reference near dense safe coverage collision
          (fun early late right =>
            NativeFinalPairedAvailability.KnownInputRead ready.context reached world early ∧
            NativeFinalPairedAvailability.ReconstructionOpening reached right ∧
            (NativeFinalSparseSource.quote
              (NativeFirstIndexSelector.selectMarked NativeGoldKeySwitchInputAncestor.marker) late).isSome = true)
          ⟨knownRead, ⟨later, laterMember, laterIndex, rfl⟩, by
            simp only [NativeFinalSparseSource.quote, marked, Option.bind_some, cut.quoted, Option.isSome_some]⟩ with
          success | failure | erasure
        · exact Or.inl (original_radix_claim ready.context ctx.prefixContext.single ctx.prefixContext.batch
            ready.memory world reached result original.2.1 later laterMember laterIndex success)
        · exact Or.inr (Or.inl failure)
        · exact Or.inr (Or.inr (Or.inl ((subset_erasure_congr program world dummy _ allocated fixed
            leftReceipt.origin allocatedOrigin).mp erasure)))
      · rcases NativeFinalColumnCases.paired_at program dummy world cut first second parameters root draw marked with
          thin | large | covered | backward | geometry
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl thin)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, second, ⟨later, laterMember, laterIndex, rfl⟩, (second.read.position_unique cut.first).symm ▸ large⟩))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, second, ⟨later, laterMember, laterIndex, rfl⟩, (second.read.position_unique cut.first).symm ▸ covered⟩)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl backward))))))))
        · obtain ⟨forward, firstSize, laterSize, shared | middle⟩ := geometry
          · obtain ⟨rightMemory, ⟨rightReceipt⟩⟩ := second.acceptance
            have laterRaw := Option.some.inj
              ((NativeFinalColumnOverlapLifetime.nativeDraw_value cut.parent NativeGoldPcsColumns.label world).symm.trans cut.draws)
            rcases native_shared_candidate program world ready.context ctx.prefixContext.single ctx.prefixContext.batch ready.memory
              reached result original.2.1 (original.2.2.trans history) framed facts.2.1.le facts.2.2.1.le positive knownReceipt knownMember
              dummy allocated allocatedOrigin _ _ _ first leftReceipt second rightReceipt parameters root fixed messages
              (Or.inl (by rw [draw, laterRaw]; exact shared)) safe coverage collision with success | matrix | family | erasure
            · exact Or.inl (original_radix_claim ready.context ctx.prefixContext.single ctx.prefixContext.batch
            ready.memory world reached result original.2.1 later laterMember laterIndex success)
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl matrix)))))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl family))))))))))
            · exact Or.inr (Or.inr (Or.inl erasure))
          · by_cases available : (recovered dummy first.decoded first.source).card ≤ 24
            · rcases NativeFinalNoNearbyColumns.accepted_confined_or_matrix first leftReceipt count available near safe with
                confined | matrix | family
              · have fails := (NativeFinalNoNearbyColumns.event_congr _ world dummy _ allocated fixed
                  leftReceipt.origin.primitive allocatedOrigin.primitive 15).mp confined
                have failsAt : OpeningConfinedFailure program dummy world ready.context reached allocated allocatedOrigin.primitive :=
                  Or.inl ⟨_, _, first, knownRead, fails⟩
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl failsAt)))))))))))
              · have fails := (NativeFinalMatrixSeparation.failure_congr program world dummy _ allocated fixed
                  leftReceipt.origin.primitive allocatedOrigin.primitive).mp matrix
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl fails)))))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl family))))))))))
            · obtain ⟨rightMemory, ⟨rightReceipt⟩⟩ := second.acceptance
              rcases NativeFinalNoNearbyColumns.paired_support_or_failure first second leftReceipt rightReceipt
                parameters root allocated fixed allocatedOrigin.primitive count near safe with confined | matrix | family | supports
              · have failsAt : OpeningConfinedFailure program dummy world ready.context reached allocated allocatedOrigin.primitive := by
                  rcases confined with early | late
                  · exact Or.inl ⟨_, _, first, knownRead, early⟩
                  · exact Or.inr ⟨_, _, second, ⟨later, laterMember, laterIndex, rfl⟩, by
                      simp only [NativeFinalSparseSource.quote, marked, Option.bind_some, cut.quoted, Option.isSome_some], late⟩
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl failsAt)))))))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl matrix)))))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl family))))))))))
              · obtain ⟨earlyHits, lateHits, geometry⟩ := supports
                by_cases same : HEq
                  (NativeFinalNoNearbyColumns.nativeHits dummy _ leftReceipt.origin.primitive
                    first.decoded first.source leftReceipt.receipt.state)
                  (NativeFinalNoNearbyColumns.nativeHits dummy _ rightReceipt.origin.primitive
                    second.decoded second.source rightReceipt.receipt.state)
                · have laterRaw := Option.some.inj
                    ((NativeFinalColumnOverlapLifetime.nativeDraw_value cut.parent NativeGoldPcsColumns.label world).symm.trans cut.draws)
                  have earlyEnough : 8 ≤ (Finset.univ.image (NativeFinalColumnOverlapLifetime.nativeDraw cut.earlier world)).card :=
                    by rw [draw]; omega
                  have laterEnough : 8 ≤ (Finset.univ.image (NativeFinalColumnOverlapLifetime.nativeDraw
                      (NativePrequeryIndexLaw.requestInput cut.parent NativeGoldPcsColumns.label
                        NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count) world)).card :=
                    by rw [laterRaw]; omega
                  rcases native_shared_candidate program world ready.context ctx.prefixContext.single ctx.prefixContext.batch ready.memory
                    reached result original.2.1 (original.2.2.trans history) framed facts.2.1.le facts.2.2.1.le positive knownReceipt knownMember
                    dummy allocated allocatedOrigin _ _ _ first leftReceipt second rightReceipt parameters root fixed messages
                    (Or.inr ⟨earlyEnough, laterEnough, same⟩) safe coverage collision with success | matrix | family | erasure
                  · exact Or.inl (original_radix_claim ready.context ctx.prefixContext.single ctx.prefixContext.batch
                      ready.memory world reached result original.2.1 later laterMember laterIndex success)
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl matrix)))))))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl family))))))))))
                  · exact Or.inr (Or.inr (Or.inl erasure))
                · obtain ⟨overlap, supported, conflict, exhausted⟩ := geometry.resolve_left same
                  have confined := NativeFinalNoNearbyColumns.conflicting_support_failure first second leftReceipt rightReceipt
                    parameters allocated fixed allocatedOrigin.primitive conflict safe
                  obtain ⟨few, firstMax, outside⟩ := middle
                  have certificate : (if retainOpeningKeys then
                      PublicInputFitAt program world dummy cut.earlier reached.product.front.table.values ∧
                      PublicMatchingSupportAt program world dummy cut.earlier reached.product.front.table.values
                        ((NativeFinalNoNearbyColumns.nativeHits dummy _ leftReceipt.origin.primitive
                          first.decoded first.source leftReceipt.receipt.state).image Fin.val) else True) ∨
                      NativeFinalMatrixSeparation.Failure dummy allocated allocatedOrigin.primitive program world ∨
                      NativeRootFamilyLifetime.Bad dummy (run program world).run.2 ∨
                      SubsetErasure (Memory := Memory) program world dummy allocated allocatedOrigin := by
                    cases retainOpeningKeys
                    · exact Or.inl trivial
                    · have enough : 8 ≤ (Finset.univ.image
                          (NativeFinalColumnOverlapLifetime.nativeDraw cut.earlier world)).card := by
                        rw [draw]
                        exact firstSize
                      exact native_known_input_subset_reference program world ready.context ctx.prefixContext.single
                        ctx.prefixContext.batch ready.memory reached result original.2.1 (original.2.2.trans history)
                        framed facts.2.1.le facts.2.2.1.le positive knownReceipt knownMember dummy allocated
                        allocatedOrigin cut.earlier first leftReceipt fixed messages enough safe coverage collision
                        (fun separated contained work view index contextAt logAt drawAt fits equal => by
                          have inputFit : PublicInputSubsetFit program world dummy cut.earlier _ first
                              leftReceipt.origin leftReceipt.size leftReceipt.quota reached.product.front.table.values :=
                            ⟨work, view, index, contextAt, logAt, drawAt, fits, equal⟩
                          have bits : NativeGoldBlockCode.logSize
                              (knownReceipt.call.context ready.context.front.tables ready.context.front.fieldFuel
                                knownReceipt.before).parameters.code = 5 := by
                            unfold NativeGoldBlockCode.logSize
                            rw [leftReceipt.domain]
                            decide +kernel
                          obtain ⟨coeff, length, shape, same, table⟩ := public_input_fit_identifies_matching_support
                            first leftReceipt _ inputFit bits count enough separated contained
                          exact ⟨⟨_, first, leftReceipt.origin, leftReceipt.size, leftReceipt.quota, inputFit⟩,
                            _, first, leftReceipt.origin, coeff, length, shape, congrArg (Finset.image Fin.val) same.symm, table⟩)
                  let laterKey := NativePrequeryIndexLaw.requestInput cut.parent NativeGoldPcsColumns.label
                    NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count
                  let laterContext := later.call.context reached.context.runtime.tables
                    reached.context.runtime.fieldFuel later.before
                  have laterCertificate : OriginalRadixClaim ready.context reached ∨
                      (if retainOpeningKeys then NonpublicMatchingSupportAt program world dummy laterKey
                        reached.product.front.table.values
                        ((NativeFinalNoNearbyColumns.nativeHits dummy laterContext rightReceipt.origin.primitive
                          second.decoded second.source rightReceipt.receipt.state).image Fin.val) else True) ∨
                      NativeFinalMatrixSeparation.Failure dummy allocated allocatedOrigin.primitive program world ∨
                      NativeRootFamilyLifetime.Bad dummy (run program world).run.2 := by
                    cases retainOpeningKeys
                    · exact Or.inr (Or.inl trivial)
                    · by_cases correct : PublicFold laterContext reached.product.front.table.values
                      · exact Or.inl (original_radix_claim ready.context ctx.prefixContext.single ctx.prefixContext.batch
                          ready.memory world reached result original.2.1 later laterMember laterIndex correct)
                      · have rightFixed : laterContext.parameters = allocated.parameters := parameters.symm.trans fixed
                        have rightMessages : laterContext.parameters.code.messageBlocks.val = 8 := by
                          rw [rightFixed]
                          exact messages
                        have laterRaw := Option.some.inj
                          ((NativeFinalColumnOverlapLifetime.nativeDraw_value cut.parent NativeGoldPcsColumns.label world).symm.trans
                            cut.draws)
                        have laterEnough : 8 ≤ (Finset.univ.image
                            (NativeFinalColumnOverlapLifetime.nativeDraw laterKey world)).card := by
                          dsimp only [laterKey]
                          rw [laterRaw]
                          exact laterSize
                        rcases nonpublic_matching_support_of_wrong_fold second rightReceipt _ correct
                            rightMessages laterEnough safe with fit | matrix | family
                        · exact Or.inr (Or.inl fit)
                        · exact Or.inr (Or.inr (Or.inl ((NativeFinalMatrixSeparation.failure_congr program world
                            dummy laterContext allocated rightFixed rightReceipt.origin.primitive
                            allocatedOrigin.primitive).mp matrix)))
                        · exact Or.inr (Or.inr (Or.inr family))
                  rcases laterCertificate with success | laterFit | matrix | family
                  · exact Or.inl success
                  · rcases certificate with certificate | matrix | family | erasure
                    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨cut, _, _, first, second, leftMemory, rightMemory, leftReceipt, rightReceipt,
                        parameters, root, fixed, draw, marked, (by
                          have known : NativeFinalPairedAvailability.KnownInput ready.context reached _ :=
                            ⟨knownReceipt, knownMember, rfl, leftParams⟩
                          cases retainOpeningKeys
                          · exact known
                          · exact ⟨known, knownRead, laterRead, sharedReads⟩),
                        ⟨later, laterMember, laterIndex, rfl⟩, forward, firstSize, laterSize, few, firstMax, outside,
                        by omega, near, earlyHits, lateHits, same, (by
                          cases retainOpeningKeys
                          · exact conflict
                          · exact ⟨conflict, overlap, supported, exhausted, certificate.1, certificate.2, laterFit⟩), confined⟩))))))))))))
                    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl matrix)))))))))
                    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl family))))))))))
                    · exact Or.inr (Or.inr (Or.inl erasure))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl matrix)))))))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl family))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, first, knownRead, Nat.lt_of_not_ge dense⟩))))

theorem verifier_cases_in_history {A Memory : Type} (program : Program A) (ctx : NativeGoldPbsFinalMarker.Context Memory) (memory : Memory)
    (dummy : Digest) (world : World) (ready : NativeGoldPbsFinalMarker.Ready Memory)
    (reached : NativeGoldKeySwitchProgram.Reached Memory) (result : NativeGoldKeySwitchExtraction.Outcome Memory)
    (executed : (run (NativeGoldPbsFinalMarker.program ctx memory) world).run.1 = some (ready, .verification reached result))
    (history : (run (NativeGoldPbsFinalMarker.program ctx memory) world).run.2.Sublist (run program world).run.2)
    (small : NativeGoldPbsFinalMarker.RoleBounds ctx) (publicBounds : NativeGoldPbsFinalMarker.PublicBounds ctx)
    (domain : (NativeGoldPbsPrefixMarker.roles ctx.prefixContext.bundle 14).code.blocks.val = 32)
    (quota : ∀ index, (ctx.prefixContext.bundle.specification.roles index).queries.val = 128)
    (width : 3 ≤ (NativeGoldPbsPrefixMarker.roles ctx.prefixContext.bundle 14).width.val)
    (allocated : Context) (allocation : allocated.parameters = NativeGoldPbsPrefixMarker.roles ctx.prefixContext.bundle 14)
    (allocatedOrigin : CacheBackedSingleOpening.Origin allocated)
    (messages : allocated.parameters.code.messageBlocks.val = 8)
    (safe : ¬ CheckpointAvailability.Disagreement NativeGoldColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
      (NativeGoldBatchFamilyAvailability.reconstructed dummy (run program world).run.2))
    (coverage : ¬ ProgramReceiptCoverage.Bad program world)
    (collision : ¬ ProgramReceiptCollision.Bad program world) :
    OriginalRadixClaim ready.context reached ∨
    NativeFinalFixedResponse.PairedFailure program dummy allocated world ∨
    SubsetErasure (Memory := Memory) program world dummy allocated allocatedOrigin ∨
    (∃ position profile, SingleOpeningEarlyReceiptBound.event profile OracleProgramMachine.step
      (runPrefix position program world).run world) ∨
    SparseFailure program dummy world ∨
    NativeFinalColumnCases.Thin program world ∨ NativeFinalColumnCases.Large program world ∨
    NativeFinalColumnCases.Covered program dummy world ∨ NativeFinalColumnCases.Backward program world ∨
    NativeFinalMatrixSeparation.Failure dummy allocated allocatedOrigin.primitive program world ∨
    NativeRootFamilyLifetime.Bad dummy (run program world).run.2 ∨
    NativeFinalNoNearbyColumns.Failure dummy allocated allocatedOrigin.primitive program world ∨
    ∃ (cut : NativeGoldKeySwitchInputRadixQuote.Cut program world) (left right : Context)
      (first : AtCut program dummy world left cut.earlier)
      (second : AtCut program dummy world right (NativePrequeryIndexLaw.requestInput cut.parent
        NativeGoldPcsColumns.label NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count))
      (receiptMemory rightMemory : Type) (receipt : AcceptedReceipt (Memory := receiptMemory) program world left cut.earlier)
      (rightReceipt : AcceptedReceipt (Memory := rightMemory) program world right
        (NativePrequeryIndexLaw.requestInput cut.parent NativeGoldPcsColumns.label
          NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count)),
      left.parameters = right.parameters ∧ left.root = right.root ∧ left.parameters = allocated.parameters ∧
      NativeFinalColumnOverlapLifetime.nativeDraw cut.earlier world = cut.firstDraw ∧
      NativeFirstIndexSelector.selectMarked NativeGoldKeySwitchInputAncestor.marker
        (NativePrequeryIndexLaw.requestInput cut.parent NativeGoldPcsColumns.label
          NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count) = some cut.earlier ∧
      NativeFinalPairedAvailability.KnownInput ready.context reached left ∧
      NativeFinalPairedAvailability.ReconstructionOpening reached right ∧
      first.read.position < cut.first.position ∧
      8 ≤ (Finset.univ.image cut.firstDraw).card ∧ 8 ≤ (Finset.univ.image cut.laterDraw).card ∧
      (Finset.univ.image cut.firstDraw ∩ Finset.univ.image cut.laterDraw).card < 8 ∧
      (Finset.univ.image cut.firstDraw).card ≤ 24 ∧
      8 ≤ ((NativeFinalSparseSource.known dummy second.decoded.field.data.context second.decoded.field.data.root second.source) \
        Finset.univ.image cut.firstDraw).card ∧
      25 ≤ (recovered dummy first.decoded first.source).card ∧
      (¬ ∃ reference, Near first receipt.origin receipt.size reference) ∧
      let a := NativeFinalNoNearbyColumns.nativeHits dummy left receipt.origin.primitive
        first.decoded first.source receipt.receipt.state
      let b := NativeFinalNoNearbyColumns.nativeHits dummy right rightReceipt.origin.primitive
        second.decoded second.source rightReceipt.receipt.state
      (16 ≤ a.card ∧ a.card ≤ 23) ∧ (16 ≤ b.card ∧ b.card ≤ 23) ∧ ¬ HEq a b ∧ a.card + b.card ≤ 39 ∧
        NativeFinalNoNearbyColumns.Failure dummy allocated allocatedOrigin.primitive program world 19 := by
  have split := verifier_cases_in_history_at_cut program ctx memory dummy world ready reached result executed history
    small publicBounds domain quota width allocated allocation allocatedOrigin messages safe coverage collision
  have large : ReconstructionOverlap program dummy world reached (NativeFinalColumnCases.LargeAt program world) →
      NativeFinalColumnCases.Large program world := by
    rintro ⟨_, _, cut, _, hit⟩
    exact ⟨cut.read.position, hit⟩
  have covered : ReconstructionOverlap program dummy world reached (NativeFinalColumnCases.CoveredAt program dummy world) →
      NativeFinalColumnCases.Covered program dummy world := by
    rintro ⟨_, _, cut, _, hit⟩
    exact ⟨cut.read.position, hit⟩
  rcases split with good | fixed | subset | early | sparse | thin | largeHit | coveredHit | backward | matrix | family | confined | residual
  · exact (Or.inl good)
  · exact (Or.inr (Or.inl fixed.erase))
  · exact (Or.inr (Or.inr (Or.inl subset)))
  · exact (Or.inr (Or.inr (Or.inr (Or.inl early))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl sparse.failure)))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl thin))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (large largeHit))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (covered coveredHit)))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl backward)))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl matrix))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl family)))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl confined.failure))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr residual))))))))))))

theorem verifier_cases {Memory : Type} (ctx : NativeGoldPbsFinalMarker.Context Memory) (memory : Memory)
    (dummy : Digest) (world : World) (ready : NativeGoldPbsFinalMarker.Ready Memory)
    (reached : NativeGoldKeySwitchProgram.Reached Memory) (result : NativeGoldKeySwitchExtraction.Outcome Memory)
    (executed : (run (NativeGoldPbsFinalMarker.program ctx memory) world).run.1 = some (ready, .verification reached result))
    (small : NativeGoldPbsFinalMarker.RoleBounds ctx) (publicBounds : NativeGoldPbsFinalMarker.PublicBounds ctx)
    (domain : (NativeGoldPbsPrefixMarker.roles ctx.prefixContext.bundle 14).code.blocks.val = 32)
    (quota : ∀ index, (ctx.prefixContext.bundle.specification.roles index).queries.val = 128)
    (width : 3 ≤ (NativeGoldPbsPrefixMarker.roles ctx.prefixContext.bundle 14).width.val)
    (allocated : Context) (allocation : allocated.parameters = NativeGoldPbsPrefixMarker.roles ctx.prefixContext.bundle 14)
    (allocatedOrigin : CacheBackedSingleOpening.Origin allocated)
    (messages : allocated.parameters.code.messageBlocks.val = 8)
    (safe : ¬ CheckpointAvailability.Disagreement NativeGoldColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
      (NativeGoldBatchFamilyAvailability.reconstructed dummy (run (NativeGoldPbsFinalMarker.program ctx memory) world).run.2))
    (coverage : ¬ ProgramReceiptCoverage.Bad (NativeGoldPbsFinalMarker.program ctx memory) world)
    (collision : ¬ ProgramReceiptCollision.Bad (NativeGoldPbsFinalMarker.program ctx memory) world) :
    let program := NativeGoldPbsFinalMarker.program ctx memory
    OriginalRadixClaim ready.context reached ∨
    NativeFinalFixedResponse.PairedFailure program dummy allocated world ∨
    SubsetErasure (Memory := Memory) program world dummy allocated allocatedOrigin ∨
    (∃ position profile, SingleOpeningEarlyReceiptBound.event profile OracleProgramMachine.step
      (runPrefix position program world).run world) ∨
    SparseFailure program dummy world ∨
    NativeFinalColumnCases.Thin program world ∨ NativeFinalColumnCases.Large program world ∨
    NativeFinalColumnCases.Covered program dummy world ∨ NativeFinalColumnCases.Backward program world ∨
    NativeFinalMatrixSeparation.Failure dummy allocated allocatedOrigin.primitive program world ∨
    NativeRootFamilyLifetime.Bad dummy (run program world).run.2 ∨
    NativeFinalNoNearbyColumns.Failure dummy allocated allocatedOrigin.primitive program world ∨
    ∃ (cut : NativeGoldKeySwitchInputRadixQuote.Cut program world) (left right : Context)
      (first : AtCut program dummy world left cut.earlier)
      (second : AtCut program dummy world right (NativePrequeryIndexLaw.requestInput cut.parent
        NativeGoldPcsColumns.label NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count))
      (receiptMemory rightMemory : Type) (receipt : AcceptedReceipt (Memory := receiptMemory) program world left cut.earlier)
      (rightReceipt : AcceptedReceipt (Memory := rightMemory) program world right
        (NativePrequeryIndexLaw.requestInput cut.parent NativeGoldPcsColumns.label
          NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count)),
      left.parameters = right.parameters ∧ left.root = right.root ∧ left.parameters = allocated.parameters ∧
      NativeFinalColumnOverlapLifetime.nativeDraw cut.earlier world = cut.firstDraw ∧
      NativeFirstIndexSelector.selectMarked NativeGoldKeySwitchInputAncestor.marker
        (NativePrequeryIndexLaw.requestInput cut.parent NativeGoldPcsColumns.label
          NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count) = some cut.earlier ∧
      NativeFinalPairedAvailability.KnownInput ready.context reached left ∧
      NativeFinalPairedAvailability.ReconstructionOpening reached right ∧
      first.read.position < cut.first.position ∧
      8 ≤ (Finset.univ.image cut.firstDraw).card ∧ 8 ≤ (Finset.univ.image cut.laterDraw).card ∧
      (Finset.univ.image cut.firstDraw ∩ Finset.univ.image cut.laterDraw).card < 8 ∧
      (Finset.univ.image cut.firstDraw).card ≤ 24 ∧
      8 ≤ ((NativeFinalSparseSource.known dummy second.decoded.field.data.context second.decoded.field.data.root second.source) \
        Finset.univ.image cut.firstDraw).card ∧
      25 ≤ (recovered dummy first.decoded first.source).card ∧
      (¬ ∃ reference, Near first receipt.origin receipt.size reference) ∧
      let a := NativeFinalNoNearbyColumns.nativeHits dummy left receipt.origin.primitive
        first.decoded first.source receipt.receipt.state
      let b := NativeFinalNoNearbyColumns.nativeHits dummy right rightReceipt.origin.primitive
        second.decoded second.source rightReceipt.receipt.state
      (16 ≤ a.card ∧ a.card ≤ 23) ∧ (16 ≤ b.card ∧ b.card ≤ 23) ∧ ¬ HEq a b ∧ a.card + b.card ≤ 39 ∧
        NativeFinalNoNearbyColumns.Failure dummy allocated allocatedOrigin.primitive program world 19 :=
  verifier_cases_in_history (NativeGoldPbsFinalMarker.program ctx memory) ctx memory dummy world ready reached
    result executed (List.Sublist.refl _) small publicBounds domain quota width allocated allocation allocatedOrigin
    messages safe coverage collision

end
end FormalProof4FHE.HasteBoots.NativeFinalPublicReconstruction
