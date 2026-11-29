module
public import FormalProof4FHE.HasteBoots.NativeFinalFixedResponse
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInputOpening
@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeFinalNearbySubset
open NativeFinalFixedResponse (Position Coefficients Near Claim domain32 word recovered)
open NativeGoldKeySwitchInputNearDecoder (Subset subsetWord subsetDecoder)
open NativeGoldPcsExecution (Context)
open NativeRootMessage (Digest)
open OracleProgram (Program run runPrefix)
open InputIndexedOracle (World Input)
open NativeFields (Goldilocks)
noncomputable section

def Represents {A : Type} {program : Program A} {world : World}
    {dummy : Digest} {ctx : Context} {key : Input}
    (cut : NativeFinalPairedAvailability.AtCut program dummy world ctx key)
    (origin : CacheBackedSingleOpening.Origin ctx) (reference : Coefficients ctx) (index : Subset ctx.parameters) : Prop :=
  ResponseCoefficients.sourceCandidate (GoldCommonSourceTable.domain ctx.parameters origin.primitive)
    Finset.univ (GoldCommonSourceTable.word ctx.parameters dummy cut.decoded.field.data.context ctx.root cut.source)
    index = reference

/-- A radius-eight reference with at least sixteen available columns is
represented in the original decoder family before either column draw. -/
theorem reference_index {A : Type} {program : Program A} {world : World}
    {dummy : Digest} {ctx : Context} {key : Input}
    (cut : NativeFinalPairedAvailability.AtCut program dummy world ctx key)
    (origin : CacheBackedSingleOpening.Origin ctx)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32)
    (messages : ctx.parameters.code.messageBlocks.val = 8)
    (reference : Coefficients ctx) (near : Near cut origin size reference)
    (dense : 16 ≤ (recovered dummy cut.decoded cut.source).card) :
    ∃ index : Subset ctx.parameters, Represents cut origin reference index := by
  classical
  let domain := domain32 ctx origin.primitive size
  let available := recovered dummy cut.decoded cut.source
  let raw := word dummy ctx cut.decoded cut.source size
  change ResponseCoefficients.nearbySource domain available raw 8 = some reference at near
  have close : (ResponseCoefficients.sourceDiscrepancies domain available raw reference).card ≤ 8 := by
    unfold ResponseCoefficients.nearbySource at near
    split at near
    · cases near
      exact Classical.choose_spec ‹_›
    · contradiction
  obtain ⟨selected, same⟩ := ResponseCoefficients.exists_sourceCandidate_eq_of_discrepancies
    domain available raw reference 8 close (by rw [messages]; exact dense)
  let reindex := (finCongr size.symm).toEmbedding
  let points := selected.val.map reindex
  have count : points.card = ctx.parameters.code.messageBlocks.val := by
    rw [Finset.card_map]
    exact (Finset.mem_powersetCard.mp selected.property).2
  let index : Subset ctx.parameters :=
    ⟨points, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, count⟩⟩
  let nativeDomain := GoldCommonSourceTable.domain ctx.parameters origin.primitive
  let nativeRaw := GoldCommonSourceTable.word ctx.parameters dummy cut.decoded.field.data.context ctx.root cut.source
  obtain ⟨candidate, _, unique⟩ := ResponseCoefficients.existsUnique_source_on_columns nativeDomain points nativeRaw count
  refine ⟨index, (unique _ (ResponseCoefficients.sourceCandidate_fits nativeDomain Finset.univ nativeRaw index)).trans
    (unique reference ?_).symm⟩
  intro pos member row
  obtain ⟨original, belongs, rfl⟩ := Finset.mem_map.mp member
  have agree := ResponseCoefficients.sourceCandidate_fits domain available raw selected original belongs row
  rw [same] at agree
  change BlockEncoder.encode nativeDomain (reference row) (reindex original) =
    SingleOpeningSelectedWord.word dummy cut.decoded.field.data.context ctx.root ctx cut.source (reindex original) row
  rw [← cut.rootAt]
  exact agree

/-- The coordinates used by a nearby table after dropping row padding. -/
def referenceCube (ctx : Context) (capacity : GoldCommonSourceTable.Capacity ctx.parameters)
    (arity back : ℕ) (length : ctx.parameters.code.messageLength.val = 2^back)
    (shape : arity = ctx.parameters.leftVariables.val + back) (reference : Coefficients ctx) :
    MatrixFold.Cube arity → Fin ctx.parameters.width.val → Goldilocks :=
  QueryReindex.source shape (QueryRectangularNativeMeaning.source ctx.parameters back length
    (fun left right lane => RowLayout.recover capacity (reference (left, lane)) right))

theorem referenceCube_congr (left right : Context) (parameters : left.parameters = right.parameters)
    (leftCapacity : GoldCommonSourceTable.Capacity left.parameters)
    (rightCapacity : GoldCommonSourceTable.Capacity right.parameters)
    (arity back : ℕ) (leftLength : left.parameters.code.messageLength.val = 2^back)
    (rightLength : right.parameters.code.messageLength.val = 2^back)
    (leftShape : arity = left.parameters.leftVariables.val + back)
    (rightShape : arity = right.parameters.leftVariables.val + back)
    (reference : Coefficients left) :
    HEq (referenceCube left leftCapacity arity back leftLength leftShape reference)
      (referenceCube right rightCapacity arity back rightLength rightShape
        (cast (NativeFinalFixedResponse.coefficientsType parameters) reference)) := by
  cases left
  cases right
  simp only at parameters
  cases parameters
  rfl

theorem accepted_fold_reference {world : World} (ctx : Context)
    (origin : CacheBackedSingleOpening.Origin ctx)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32)
    (messages : ctx.parameters.code.messageBlocks.val = 8)
    (reference : Coefficients ctx) (claim : Claim ctx origin size reference)
    (work : NativeGoldPcsWorkers.Prepared) (prepared : (run ctx.prefix world).run.1 = .prepared work)
    (arity back : ℕ) (length : ctx.parameters.code.messageLength.val = 2^back)
    (shape : arity = ctx.parameters.leftVariables.val + back)
    (actual : ExtensionQuery.Broadcast Goldilocks ctx.parameters.width.val arity)
    (read : NativeGoldCoefficientsQuery.interpret ctx.parameters.width.val arity ⟨ctx.query.models, none⟩ = some actual) :
    ctx.claimed.val.map NativeFieldRepresentation.goldValue = List.ofFn
      (actual.query.fold (referenceCube ctx origin.capacity arity back length shape reference)) := by
  let domain := domain32 ctx origin.primitive size
  have enough : ctx.parameters.code.messageBlocks.val ≤ Fintype.card Position := by
    rw [messages, Fintype.card_fin]; decide
  let encoded := fun pos row => BlockEncoder.encode domain (reference row) pos
  have table : RectangularMatrixResponse.extractTable domain origin.capacity encoded =
      fun left right lane => RowLayout.recover origin.capacity (reference (left, lane)) right := by
    funext left right lane
    simp only [RectangularMatrixResponse.extractTable, encoded, ResponseCoefficients.decode_encode domain enough]
  have fold := QueryRectangularNativeMeaning.fold_source_arity ctx.parameters ctx.query back actual read length shape
    (RectangularMatrixResponse.extractTable domain origin.capacity encoded)
  rw [← NativeGoldSingleSourceMeaning.claimed_words ctx world work prepared]
  apply congrArg List.ofFn
  calc
    _ = _ := claim
    _ = _ := fold.symm
    _ = _ := by rw [table]; rfl

theorem subset_source_reference {A : Type} {program : Program A} {world : World}
    {dummy : Digest} {ctx : Context} {key : Input}
    (cut : NativeFinalPairedAvailability.AtCut program dummy world ctx key)
    (origin : CacheBackedSingleOpening.Origin ctx)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32)
    (messages : ctx.parameters.code.messageBlocks.val = 8)
    (reference : Coefficients ctx) (index : Subset ctx.parameters)
    (represents : Represents cut origin reference index)
    (arity back : ℕ) (length : ctx.parameters.code.messageLength.val = 2^back)
    (shape : arity = ctx.parameters.leftVariables.val + back) :
    NativeGoldKeySwitchInputCandidate.source
      (subsetDecoder ctx.parameters origin.primitive origin.capacity dummy arity back length shape index)
      cut.decoded.field.data.context ctx.root (run program world).run.2 =
      referenceCube ctx origin.capacity arity back length shape reference := by
  have retained := SingleOpeningFirstFieldSource.recover_append dummy (runPrefix cut.read.position program world).run.2
    ((run program world).run.2.drop cut.read.position) cut.decoded.field cut.source cut.frozen
  rw [cut.read.history, List.take_append_drop] at retained
  have owner := SourceHistoryOwnerLog.single_recovered dummy (run program world).run.2 cut.decoded.field
    (SingleOpeningFirstFieldSource.linked_field_parsed _ _ cut.parsed) cut.source retained
  rw [cut.rootAt] at owner
  have enough : ctx.parameters.code.messageBlocks.val ≤ Fintype.card (Fin (2^NativeGoldBlockCode.logSize ctx.parameters.code)) := by
    rw [messages, Fintype.card_fin, size]; decide
  let domain := GoldCommonSourceTable.domain ctx.parameters origin.primitive
  have table : RectangularMatrixResponse.extractTable domain origin.capacity
      (fun position row => BlockEncoder.encode domain (reference row) position) =
      fun left right lane => RowLayout.recover origin.capacity (reference (left, lane)) right := by
    funext left right lane
    simp only [RectangularMatrixResponse.extractTable, ResponseCoefficients.decode_encode domain enough]
  unfold Represents at represents
  simp only [NativeGoldKeySwitchInputCandidate.source, owner, subsetDecoder, subsetWord, represents, referenceCube]
  exact congrArg (fun extracted => QueryReindex.source shape
    (QueryRectangularNativeMeaning.source ctx.parameters back length extracted)) table

/-- The native query fold of a fixed subset decoder gives the accepted
claim against the nearby reference. -/
theorem claim_matches_subset {A : Type} {program : Program A} {world : World}
    {dummy : Digest} {ctx : Context} {key : Input}
    (cut : NativeFinalPairedAvailability.AtCut program dummy world ctx key)
    (origin : CacheBackedSingleOpening.Origin ctx)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32)
    (messages : ctx.parameters.code.messageBlocks.val = 8)
    (reference : Coefficients ctx) (near : Near cut origin size reference)
    (dense : 16 ≤ (recovered dummy cut.decoded cut.source).card)
    (claim : Claim ctx origin size reference)
    (work : NativeGoldPcsWorkers.Prepared)
    (prepared : (run ctx.prefix world).run.1 = .prepared work)
    (arity back : ℕ) (length : ctx.parameters.code.messageLength.val = 2^back)
    (shape : arity = ctx.parameters.leftVariables.val + back)
    (actual : ExtensionQuery.Broadcast Goldilocks ctx.parameters.width.val arity)
    (read : NativeGoldCoefficientsQuery.interpret ctx.parameters.width.val arity ⟨ctx.query.models, none⟩ = some actual) :
    ∃ index : Subset ctx.parameters, Represents cut origin reference index ∧
      ctx.claimed.val.map NativeFieldRepresentation.goldValue =
        List.ofFn (actual.query.fold
          (NativeGoldKeySwitchInputCandidate.source
            (subsetDecoder ctx.parameters origin.primitive origin.capacity dummy arity back length shape index)
            cut.decoded.field.data.context ctx.root (run program world).run.2)) := by
  obtain ⟨index, represents⟩ := reference_index cut origin size messages reference near dense
  refine ⟨index, represents, ?_⟩
  rw [subset_source_reference cut origin size messages reference index represents arity back length shape]
  exact accepted_fold_reference ctx origin size messages reference claim work prepared arity back length shape actual read

open NativeGoldKeySwitchInputOpening (openingContext)

/-- At the native known-input receipt, the decoder of the nearby reference
equals the public table, except at an original compression erasure. -/
theorem known_input_reference_or_erasure {A Memory : Type} (program : Program A)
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
    (checked : NativeGoldRelationOpenings.Checked ctx.tables ctx.fieldFuel single ctx.workerFuel world receipt)
    (dummy : Digest) (key : Input)
    (cut : NativeFinalPairedAvailability.AtCut program dummy world (openingContext ctx receipt) key)
    (origin : CacheBackedSingleOpening.Origin (openingContext ctx receipt))
    (size : 2^NativeGoldBlockCode.logSize (openingContext ctx receipt).parameters.code = 32)
    (messages : (openingContext ctx receipt).parameters.code.messageBlocks.val = 8)
    (reference : Coefficients (openingContext ctx receipt)) (near : Near cut origin size reference)
    (dense : 16 ≤ (recovered dummy cut.decoded cut.source).card)
    (claim : Claim (openingContext ctx receipt) origin size reference)
    (coverage : ¬ ProgramReceiptCoverage.Bad program world)
    (collision : ¬ ProgramReceiptCollision.Bad program world) :
    let pcs := openingContext ctx receipt
    let prepared := (NativeGoldPcsProgram.completed_origin pcs single ctx.workerFuel receipt.memory world
      receipt.work receipt.completion checked.1).prepared
    let geom := SingleOpeningExtractedTableMeaning.prepared_dimensions pcs world receipt.work prepared
    ∃ index : Subset pcs.parameters, Represents cut origin reference index ∧
      let decoder := subsetDecoder pcs.parameters origin.primitive origin.capacity dummy
        pcs.parameters.numVariables.val (pcs.parameters.numVariables.val - pcs.parameters.leftVariables.val) geom.2 geom.1 index
      NativeGoldKeySwitchInputCandidate.difference decoder work.bound.context ctx.input.proof.input (run program world).run.2
        ctx.table.values = 0 ∨
      ∃ position, NativeGoldKeySwitchInputLifetime.Event (Memory := Memory) program pcs.parameters.width decoder dummy position world := by
  let pcs := openingContext ctx receipt
  let prepared := (NativeGoldPcsProgram.completed_origin pcs single ctx.workerFuel receipt.memory world
    receipt.work receipt.completion checked.1).prepared
  let geom := SingleOpeningExtractedTableMeaning.prepared_dimensions pcs world receipt.work prepared
  have params : pcs.parameters = ctx.input.parameters 3 := congrArg (fun key => key.parameters) source
  have widthEq := congrArg (fun value => value.width) params
  have root : pcs.root = ctx.input.proof.input := congrArg (fun key => key.root) source
  have executed := NativeGoldKeySwitchInput.program_origin ctx single memory world work (.done progress) computed
  have hashed := cut.contextAt
  rw [params, NativeGoldKeySwitchInputOpening.bound_context ctx world work executed.1] at hashed
  have context := (Option.some.inj hashed).symm
  obtain ⟨actual, read⟩ := QueryNativeInterpretationComplete.prepared pcs world receipt.work prepared
  obtain ⟨index, represents, fold⟩ := claim_matches_subset cut origin size messages reference near dense claim
    receipt.work prepared _ _ geom.2 geom.1 actual read
  rw [context, root] at fold
  have sampled := QueryRectangularNativeMeaning.interpreted_list pcs.parameters.width.val pcs.parameters.numVariables.val _ actual read
  change actual.query.toList = receipt.call.query.models.map (NativeGoldPackedMeaning.pairValue pcs.parameters.width.val) at sampled
  rw [query, (NativeGoldKeySwitchInput.prepare_spec ctx work.bound work.sampled work executed.2.2.1).2.2.1] at sampled
  have geometry := NativeGoldKeySwitchTables.input_spec ctx.input ctx.table constructed
  have table : ctx.table = ⟨pcs.parameters.numVariables.val, pcs.parameters.width.val, ctx.table.values⟩ := by
    rw [params, ← geometry.2.2.1, ← geometry.2.2.2.1]
  rw [table] at evaluated
  obtain ⟨publicQuery, publicSampled, publicFold⟩ :=
    NativeGoldKeySwitchInputLifetime.reference_evaluation _ _ _ _ _ evaluated
  have queryEq := NativeGoldKeySwitchInputLifetime.query_eq_of_list actual.query publicQuery (sampled.trans publicSampled.symm)
  rw [← queryEq] at publicFold
  have agrees := List.ofFn_injective (fold.symm.trans publicFold)
  refine ⟨index, represents, ?_⟩
  let decoder := subsetDecoder pcs.parameters origin.primitive origin.capacity dummy pcs.parameters.numVariables.val
    (pcs.parameters.numVariables.val - pcs.parameters.leftVariables.val) geom.2 geom.1 index
  by_cases difference : NativeGoldKeySwitchInputCandidate.difference decoder work.bound.context ctx.input.proof.input
      (run program world).run.2 ctx.table.values = 0
  · exact Or.inl difference
  · exact Or.inr (NativeGoldKeySwitchInputLifetime.witness_of_agreement_at_width program ctx single memory world work progress
      computed observed framed tableSize pcs.parameters.width widthEq (by rw [widthEq]; exact positive)
      decoder dummy actual.query sampled difference agrees coverage collision)

/-- The member chosen by the paired cut is the unique receipt of the
original public-input stage, including its original compression query. -/
theorem native_known_input {A Memory : Type} (program : Program A) (world : World)
    (ctx : NativeGoldKeySwitchProgram.Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (reached : NativeGoldKeySwitchProgram.Reached Memory)
    (result : NativeGoldKeySwitchExtraction.Outcome Memory)
    (computed : (run (NativeGoldKeySwitchProgram.program ctx single batch memory) world).run.1 = .verification reached result)
    (observed : (run (NativeGoldKeySwitchProgram.program ctx single batch memory) world).run.2.Sublist (run program world).run.2)
    (receipt : NativeGoldRelationOpenings.Receipt Memory) (member : receipt ∈ reached.product.front.input.receipts) :
    let front := reached.product.front
    let input := NativeGoldKeySwitchPrefix.inputContext ctx.front front.bound front.table
    (run (NativeGoldKeySwitchInput.program input single memory) world).run.1 = .verification front.work (.done front.input) ∧
    (run (NativeGoldKeySwitchInput.program input single memory) world).run.2.Sublist (run program world).run.2 ∧
    NativeGoldKeySwitchTables.input input.input = some input.table ∧
    receipt.call.source = ⟨input.input.parameters 3, input.input.proof.input⟩ ∧
    receipt.call.query = front.work.query ∧
    NativeGoldPackedFold.evaluate input.table front.work.sampled.pairs = some receipt.call.value.val ∧
    NativeGoldRelationOpenings.Checked input.tables input.fieldFuel single input.workerFuel world receipt := by
  let front := reached.product.front
  let input := NativeGoldKeySwitchPrefix.inputContext ctx.front front.bound front.table
  have native := NativeGoldKeySwitchProgram.program_origin ctx single batch memory world reached result computed
  have origin := NativeGoldKeySwitchPrefix.program_origin ctx.front single batch memory world front reached.product.ntt
    reached.product.context _ native.front
  have count := (NativeGoldKeySwitchInput.initialized input single memory world front.work front.input origin.input).1
  have included : (run (NativeGoldKeySwitchInput.program input single memory) world).run.2.Sublist
      (run (NativeGoldKeySwitchProgram.program ctx single batch memory) world).run.2 := by
    rw [NativeGoldKeySwitchProgram.program_observations ctx single batch memory world reached result computed,
      NativeGoldKeySwitchNttHistory.observations _ single batch memory world front reached.product.ntt reached.product.context _ native.front]
    exact (((List.sublist_append_left _ _).trans (List.sublist_append_right _ _)).trans (List.sublist_append_left _ _))
  obtain ⟨known, knownMember, _, source, query, evaluated, checked⟩ :=
    NativeGoldKeySwitchInput.known_input_receipt input single memory world front.work front.input origin.input
  have same : receipt = known := by
    obtain ⟨only, singleton⟩ := List.length_eq_one_iff.mp count
    have atList : front.input.receipts = [only] := singleton
    have left : receipt ∈ front.input.receipts := member
    rw [atList, List.mem_singleton] at left knownMember
    exact left.trans knownMember.symm
  subst known
  exact ⟨origin.input, included.trans observed, origin.table, source, query, evaluated, checked⟩


theorem referenceCube_eq_public {A : Type} {program : Program A} {world : World}
    {dummy : Digest} {ctx : Context} {key : Input}
    (cut : NativeFinalPairedAvailability.AtCut program dummy world ctx key)
    (origin : CacheBackedSingleOpening.Origin ctx)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32)
    (messages : ctx.parameters.code.messageBlocks.val = 8)
    (reference : Coefficients ctx) (index : Subset ctx.parameters)
    (represents : Represents cut origin reference index)
    (arity back : ℕ) (length : ctx.parameters.code.messageLength.val = 2^back)
    (shape : arity = ctx.parameters.leftVariables.val + back) (words : List NativeFieldRepresentation.GoldWord)
    (zero : NativeGoldKeySwitchInputCandidate.difference
      (subsetDecoder ctx.parameters origin.primitive origin.capacity dummy arity back length shape index)
      cut.decoded.field.data.context ctx.root (run program world).run.2 words = 0) :
    referenceCube ctx origin.capacity arity back length shape reference =
      fun cell => NativeGoldPackedMeaning.value ⟨arity, ctx.parameters.width.val, words⟩
        (FlatMatrixFold.index arity cell).val := by
  rw [← subset_source_reference cut origin size messages reference index represents arity back length shape]
  funext cell
  apply sub_eq_zero.mp
  exact congrFun zero cell

/-- The shared table's public-input equality determines the reconstruction
receipt at its own query, with the native coordinate and lane ordering. -/
theorem reconstruction_fold_public {world : World} (left right : Context)
    (parameters : left.parameters = right.parameters)
    (leftCapacity : GoldCommonSourceTable.Capacity left.parameters)
    (rightOrigin : CacheBackedSingleOpening.Origin right)
    (size : 2^NativeGoldBlockCode.logSize right.parameters.code = 32)
    (messages : right.parameters.code.messageBlocks.val = 8)
    (arity back : ℕ) (leftLength : left.parameters.code.messageLength.val = 2^back)
    (rightLength : right.parameters.code.messageLength.val = 2^back)
    (leftShape : arity = left.parameters.leftVariables.val + back)
    (rightShape : arity = right.parameters.leftVariables.val + back)
    (reference : Coefficients left) (words : List NativeFieldRepresentation.GoldWord)
    (publicEq : referenceCube left leftCapacity arity back leftLength leftShape reference =
      fun cell => NativeGoldPackedMeaning.value ⟨arity, left.parameters.width.val, words⟩
        (FlatMatrixFold.index arity cell).val)
    (claim : Claim right rightOrigin size (cast (NativeFinalFixedResponse.coefficientsType parameters) reference))
    (work : NativeGoldPcsWorkers.Prepared) (prepared : (run right.prefix world).run.1 = .prepared work)
    (actual : ExtensionQuery.Broadcast Goldilocks right.parameters.width.val arity)
    (read : NativeGoldCoefficientsQuery.interpret right.parameters.width.val arity ⟨right.query.models, none⟩ = some actual) :
    right.claimed.val.map NativeFieldRepresentation.goldValue = List.ofFn
      (actual.query.fold (fun cell => NativeGoldPackedMeaning.value ⟨arity, right.parameters.width.val, words⟩
        (FlatMatrixFold.index arity cell).val)) := by
  have fold := accepted_fold_reference right rightOrigin size messages _ claim work prepared arity back rightLength rightShape actual read
  have cubes := referenceCube_congr left right parameters leftCapacity rightOrigin.capacity arity back leftLength rightLength
    leftShape rightShape reference
  cases left
  cases right
  simp only at parameters
  cases parameters
  rw [← eq_of_heq cubes, publicEq] at fold
  exact fold

end
end FormalProof4FHE.HasteBoots.NativeFinalNearbySubset
