module
public import FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarSource
public import FormalProof4FHE.HasteBoots.ConstructedGoldNativeOpeningCoverage
public import FormalProof4FHE.HasteBoots.RegistryPublicSourceObligation
public import FormalProof4FHE.HasteBoots.NativeGoldScalarPcsQuery
@[expose] public section

/-! The actual scalar query, original batch position and received raw row
determine its extension terminal. A wrong terminal is a wrong opening of the
same allocated public source and therefore has actual causal PCS coverage. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarOpening
open ClassicalGoldRoleBundle (Bundle Stage parameters)
open ConstructedGoldNativeScalarSource (Original point packed scalar)
open ConstructedGoldNativeOpening (context PublicWrong publicCube)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open NativeFields (Goldilocks)
open NativeExtensionFields (Goldilocks3 goldilocksBasis)
open NativeGoldExtensionArithmetic (Word)
open NativeGoldBatchPcsProgram (Context Prepared)
noncomputable section

def rewidth {first second n : ℕ} (same : first = second)
    (query : ExtensionQuery.Broadcast Goldilocks first n) : ExtensionQuery.Broadcast Goldilocks second n :=
  same ▸ query

private theorem read_rewidth {first second n : ℕ} (same : first = second)
    (raw : NativeGoldCoefficientsQuery.Query) (query : ExtensionQuery.Broadcast Goldilocks first n)
    (read : NativeGoldCoefficientsQuery.interpret first n raw = some query) :
    NativeGoldCoefficientsQuery.interpret second n raw = some (rewidth same query) := by
  subst second
  exact read

private theorem fold_rewidth {first second n : ℕ} (same : first = second)
    (query : ExtensionQuery.Broadcast Goldilocks first n) (table : MatrixFold.Cube n → Fin first → Goldilocks) :
    (fun lane => query.query.fold table (Fin.cast same.symm lane)) =
      (rewidth same query).query.fold (fun cell lane => table cell (Fin.cast same.symm lane)) := by
  subst second
  rfl

private theorem post_none (n width : ℕ) (rawPoint : List Word) (rawQuery : NativeGoldCoefficientsQuery.Query)
    (positive : 0 < n) (built : NativeGoldScalarQuery.scalarQuery n width rawPoint = some rawQuery) :
    rawQuery.post = none := by
  have checked := NativeGoldScalarQuery.scalarQuery_checked n width rawPoint rawQuery built
  have actual := Option.some.inj ((NativeGoldScalarQuery.scalarQuery_success n width rawPoint checked).symm.trans built)
  have length := NativeGoldScalarQuery.scalarQuery_length n width rawPoint rawQuery built
  rw [← actual,NativeGoldScalarQuery.built_length] at length
  cases high : rawPoint.drop (NativeScalarQueryShape.laneBits width) with
  | nil => rw [high,List.length_nil] at length; omega
  | cons head tail => rw [← actual]; simp only [NativeGoldScalarQuery.built.eq_def,high]

/-- Only the public width index changes; original matrices, query index and
point order remain those of this actual prepared native batch. -/
def batchQuery (bundle : Bundle) (stage : Stage) (original : Original stage) (runtime : Context)
    (world : InputIndexedOracle.World) (work : Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram (context bundle stage runtime)) world).run.1 = .prepared work)
    (index : NativeGoldBatchRectangularData.Query work) :
    ExtensionQuery.Broadcast Goldilocks 4 (parameters bundle stage).numVariables.val :=
  rewidth (ConstructedGoldRoleSourceDescriptors.source_width bundle stage original)
    (BatchOpeningNativeObligation.query (context bundle stage runtime) world work prepared index)

/-- Native construction and conversion identify the scalar query at its
original batch slot; no independent query-meaning certificate is supplied. -/
theorem batchQuery_eq_sourceQuery (bundle : Bundle) (stage : Stage) (original : Original stage) (runtime : Context)
    (world : InputIndexedOracle.World) (work : Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram (context bundle stage runtime)) world).run.1 = .prepared work)
    (index : NativeGoldBatchRectangularData.Query work) (rawPoint : List Word)
    (rawQuery : NativeGoldCoefficientsQuery.Query)
    (built : NativeGoldScalarQuery.scalarQuery (parameters bundle stage).numVariables.val 4 rawPoint = some rawQuery)
    (wire : NativeGoldPcsWire.Query) (converted : NativeGoldPcsWire.fromPairs rawQuery.pairs = some wire)
    (found : work.binding.queries.val[index.val]? = some wire) :
    batchQuery bundle stage original runtime world work prepared index =
      ExtensionLookupTerminal.sourceQuery goldilocksBasis (d := 3) (padding := 1) rfl
        (point _ rawPoint (NativeGoldScalarQuery.scalarQuery_checked _ _ _ _ built)) := by
  have models := NativeGoldPcsWire.fromPairs_spec rawQuery.pairs wire converted
  have noPost := post_none _ 4 rawPoint rawQuery
    (ConstructedGoldNativeScalarSource.row_positive bundle stage original) built
  have wireRaw : (⟨wire.models,none⟩ : NativeGoldCoefficientsQuery.Query) = rawQuery := by
    rw [models,←noPost]
  have atIndex : work.binding.queries.val.get index = wire :=
    Option.some.inj ((List.getElem?_eq_getElem index.isLt).symm.trans found)
  have nativeRead := BatchOpeningNativeObligation.query_read (context bundle stage runtime) world work prepared index
  rw [atIndex,wireRaw] at nativeRead
  have fourRead := read_rewidth (ConstructedGoldRoleSourceDescriptors.source_width bundle stage original) rawQuery _ nativeRead
  have scalarRead := NativeGoldScalarQueryMeaning.scalarQuery_sourceQuery (padding := 1)
    (parameters bundle stage).numVariables.val rawPoint (NativeGoldScalarQuery.scalarQuery_checked _ _ _ _ built)
  rw [built,Option.bind_some] at scalarRead
  exact Option.some.inj (fourRead.symm.trans scalarRead)

/-- A truthful original row makes the actual checked post-map return the
scalar MLE of this same public source. Malformed raw rows still reject. -/
theorem projected_truth (bundle : Bundle) (stage : Stage) (original : Original stage)
    (dummy contextDigest root : Digest) (history : List Observation)
    (rawPoint : List Word) (rawQuery : NativeGoldCoefficientsQuery.Query)
    (built : NativeGoldScalarQuery.scalarQuery (parameters bundle stage).numVariables.val 4 rawPoint = some rawQuery)
    (input : Fin 4 → NativeFieldRepresentation.GoldWord)
    (correct : (fun lane => NativeFieldRepresentation.goldValue (input lane)) =
      (ExtensionLookupTerminal.sourceQuery goldilocksBasis (d := 3) (padding := 1) rfl
        (point _ rawPoint (NativeGoldScalarQuery.scalarQuery_checked _ _ _ _ built))).query.fold
          (packed bundle stage original dummy contextDigest root history)) :
    (NativeGoldPostMap.project 4 rawQuery.post (List.ofFn input)).map NativeFieldWire.goldExtensionValue =
      some (ExtensionQuery.evaluate _ (point _ rawPoint (NativeGoldScalarQuery.scalarQuery_checked _ _ _ _ built))
        (scalar bundle stage original dummy contextDigest root history)) := by
  have meaning := NativeGoldScalarQueryMeaning.scalarQuery_project_truth (padding := 1)
    (parameters bundle stage).numVariables.val rawPoint (NativeGoldScalarQuery.scalarQuery_checked _ _ _ _ built)
    input (packed bundle stage original dummy contextDigest root history) correct
  rw [built,Option.bind_some] at meaning
  rw [ConstructedGoldNativeScalarSource.scalar_evaluate]
  exact meaning

/-- Literal native constructor/getter/alias/post-map receipts for one original
scalar-source row. There is no source-value or query-meaning certificate. -/
structure Terminal (bundle : Bundle) (stage : Stage) (work : Prepared) where
  index : NativeGoldBatchRectangularData.Query work
  rawPoint : List Word
  rawQuery : NativeGoldCoefficientsQuery.Query
  built : NativeGoldScalarQuery.scalarQuery (parameters bundle stage).numVariables.val 4 rawPoint = some rawQuery
  wire : NativeGoldPcsWire.Query
  converted : NativeGoldPcsWire.fromPairs rawQuery.pairs = some wire
  queryAt : work.binding.queries.val[index.val]? = some wire
  inserted : NativeLookupRequestWire.Row
  received : NativeLookupRequestWire.Row
  valueAt : work.binding.values.val[index.val]? = some inserted
  matched : NativeGoldPcsClaim.equal inserted.val received.val = true
  output : Word
  projected : NativeGoldPostMap.project 4 rawQuery.post received.val = some output

def Terminal.pointValue {bundle : Bundle} {stage : Stage} {work : Prepared}
    (terminal : Terminal bundle stage work) : Fin (2+(parameters bundle stage).numVariables.val) → Goldilocks3 :=
  point _ terminal.rawPoint (NativeGoldScalarQuery.scalarQuery_checked _ _ _ _ terminal.built)

private theorem row_ofFn (row : NativeLookupRequestWire.Row) (width : row.val.length = 4) :
    List.ofFn (fun lane : Fin 4 => row.val[lane.val]?.getD 0) = row.val := by
  apply List.ext_getElem
  · simpa only [List.length_ofFn] using width.symm
  · intro index inside other
    simp only [List.getElem_ofFn,List.getElem?_eq_getElem other,Option.getD_some]

/-- A wrong computed native scalar terminal is a false original batch
opening of the same executable public-history source. Alias rows may retain
different lazy representatives; their checked field interpretation suffices. -/
theorem terminal_wrong_implies_publicWrong (bundle : Bundle) (stage : Stage) (original : Original stage)
    (runtime : Context) (dummy : Digest) (world : InputIndexedOracle.World) (work : Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram (context bundle stage runtime)) world).run.1 = .prepared work)
    (history : List Observation) (terminal : Terminal bundle stage work)
    (wrong : NativeFieldWire.goldExtensionValue terminal.output ≠
      ExtensionQuery.evaluate _ terminal.pointValue
        (scalar bundle stage original dummy
          (InputIndexedOracle.sha512 world (GoldContextInput.bytes (parameters bundle stage))) runtime.root history)) :
    PublicWrong bundle stage runtime dummy world work prepared history := by
  classical
  by_contra safe
  have nativeCorrect :
      (fun lane : Fin (parameters bundle stage).width.val =>
        NativeGoldBatchFixedResponseData.claimed work.binding.values terminal.index.val lane.val) =
      (BatchOpeningNativeObligation.query (context bundle stage runtime) world work prepared terminal.index).query.fold
        (publicCube bundle stage runtime dummy
          (InputIndexedOracle.sha512 world (GoldContextInput.bytes (parameters bundle stage))) runtime.root history) := by
    by_contra different
    exact safe ⟨terminal.index,different⟩
  have insertedWidth := BatchClaimShape.prepared_width (context bundle stage runtime) world work prepared
    terminal.index terminal.inserted terminal.valueAt
  have fields := (NativeGoldPcsClaim.equal_iff terminal.inserted.val terminal.received.val).mp terminal.matched
  have lengths := congrArg List.length fields
  simp only [List.length_map] at lengths
  have receivedWidth : terminal.received.val.length = (parameters bundle stage).width.val := lengths.symm.trans insertedWidth
  have encoded := fields.trans (BatchClaimShape.row_encoding (parameters bundle stage).width.val terminal.received receivedWidth)
  have claimed := BatchOpeningNativeObligation.claimed_of_encoded (parameters bundle stage).width.val
    work.binding.values terminal.index.val terminal.inserted terminal.valueAt _ encoded
  rw [claimed] at nativeCorrect
  have moved := congrArg (fun values : Fin (parameters bundle stage).width.val → Goldilocks =>
    fun lane : Fin 4 => values (Fin.cast (ConstructedGoldRoleSourceDescriptors.source_width bundle stage original).symm lane)) nativeCorrect
  erw [fold_rewidth] at moved
  change (fun lane : Fin 4 => NativeFieldRepresentation.goldValue (terminal.received.val[lane.val]?.getD 0)) =
    (batchQuery bundle stage original runtime world work prepared terminal.index).query.fold
      (ScalarPublicSourceModel.publicPacked (padding := 1) (context bundle stage runtime) dummy
        (InputIndexedOracle.sha512 world (GoldContextInput.bytes (parameters bundle stage))) runtime.root history
        (ConstructedGoldArithmeticCalibration.radius stage) ((ConstructedGoldNativeOpening.origin bundle stage runtime).capacityAt _ rfl)
        (ConstructedGoldNativeOpening.geometry bundle stage runtime)
        (ConstructedGoldRoleSourceDescriptors.source_width bundle stage original)) at moved
  rw [←ConstructedGoldNativeScalarSource.packed_eq_public bundle stage original runtime,
    batchQuery_eq_sourceQuery bundle stage original runtime world work prepared terminal.index
      terminal.rawPoint terminal.rawQuery terminal.built terminal.wire terminal.converted terminal.queryAt] at moved
  have truth := projected_truth bundle stage original dummy
    (InputIndexedOracle.sha512 world (GoldContextInput.bytes (parameters bundle stage))) runtime.root history
    terminal.rawPoint terminal.rawQuery terminal.built
    (fun lane : Fin 4 => terminal.received.val[lane.val]?.getD 0) moved
  have four : terminal.received.val.length = 4 := receivedWidth.trans
    (ConstructedGoldRoleSourceDescriptors.source_width bundle stage original)
  rw [row_ofFn terminal.received four,terminal.projected,Option.map_some,Option.some.injEq] at truth
  exact wrong truth

/-- The received scalar terminal is correct, or this same accepted native
batch has an actual first-read authentication/receipt/field/column failure. -/
theorem terminal_truth_or_covered {A Memory : Type} (bundle : Bundle) (stage : Stage) (original : Original stage)
    (runtime : Context) (program : OracleProgram.Program A) (dummy : Digest) (world : InputIndexedOracle.World)
    (work : Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram (context bundle stage runtime)) world).run.1 = .prepared work)
    (terminal : Terminal bundle stage work) (choose : NativeGoldBatchPcsProgram.Scheduler Memory)
    (verifierFuel : ℕ) (memory : Memory) (decoded : NativeGoldBatchChallengeLink.View)
    (parsed : NativeGoldBatchChallengeLink.parse (NativeGoldBatchColumnRequestLaw.input
      (context bundle stage runtime) work world) = some decoded)
    (responseFits : (NativeGoldBatchResponseBinding.payload runtime.opening).length < TranscriptFrame.lengthLimit)
    (accepted : NativeGoldBatchAnySourceRisk.Accepted world (OracleProgram.run program world).run.2
      (context bundle stage runtime) choose verifierFuel memory work) :
    NativeFieldWire.goldExtensionValue terminal.output =
      ExtensionQuery.evaluate _ terminal.pointValue
        (scalar bundle stage original dummy
          (InputIndexedOracle.sha512 world (GoldContextInput.bytes (parameters bundle stage))) runtime.root
          (OracleProgram.run program world).run.2) ∨
    AcceptedBatchAdaptiveCoverage.Covered program world dummy (context bundle stage runtime)
      (ConstructedGoldNativeOpening.origin bundle stage runtime) (ConstructedGoldArithmeticCalibration.role stage) := by
  classical
  by_cases correct : NativeFieldWire.goldExtensionValue terminal.output =
      ExtensionQuery.evaluate _ terminal.pointValue
        (scalar bundle stage original dummy
          (InputIndexedOracle.sha512 world (GoldContextInput.bytes (parameters bundle stage))) runtime.root
          (OracleProgram.run program world).run.2)
  · exact Or.inl correct
  · right
    apply ConstructedGoldNativeOpeningCoverage.accepted_public_wrong_covered bundle stage runtime program world
      dummy work choose verifierFuel memory decoded parsed responseFits accepted
    exact ⟨prepared,terminal_wrong_implies_publicWrong bundle stage original runtime dummy world work prepared
      (OracleProgram.run program world).run.2 terminal correct⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarOpening
