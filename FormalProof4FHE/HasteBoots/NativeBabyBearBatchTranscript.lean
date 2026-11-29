module

public import FormalProof4FHE.HasteBoots.NativeBabyBearOpeningLineage

public import FormalProof4FHE.HasteBoots.NativeBabyBearBatchIndexKey
public import FormalProof4FHE.HasteBoots.NativeSharedSourceClaims
import all Init.Data.String.Defs

@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeBabyBearBatchTranscript

open InputIndexedOracle (World)
open NativeRootMessage (Digest)
open NativeTranscript (Transcript utf8)
open NativeUsizeMessage (Usize)
open NativeBrakedownParameters (Geometry)
open NativeBabyBearColumnAuthentication (Column)
open NativeBabyBearColumnChecks (BatchParameters BatchQueries BatchClaims RawBatchResponses QueryPair
  verifyBatch verifyBoundBatch verifyBatchClaims verifyFromParameters prepareGroups prepareResponses verifyDraws
  bindBatchResponses bindBatchQueries batchRandom interpretBatch checkBatchClaims admitCode contextInput)
open NativeFieldRepresentation (BabyWord babyOfValue)
open NativeFields (BabyBear)
open OracleProgram (Program run bind)
open NativeRootExtensionMentions (ExtendsWithoutKeySwitch)
open NativeBabyBearOpeningLineage (babyBear_append_withoutKeySwitch babyBearPrime_finished_withoutKeySwitch
  babyBearIndex_accepted_withoutKeySwitch)

/-- Retain the native index response transcript on successful batch column checks. -/
def verifyBatchTranscript (g : Geometry) (coefficientBlocks left : ℕ) {width : ℕ}
    (queries : List (List (QueryPair width))) (random : List BabyWord) (raw : RawBatchResponses)
    (parent : Transcript) (domain count : Usize) (root : Digest) (columns : List Column) :
    Program (Option Transcript) :=
  if g.blocks ≠ 2 ^ g.height ∨ domain.val ≠ g.blocks then .pure none
  else match prepareGroups left queries (raw.2.val.map Subtype.val) with
    | none => .pure none
    | some (_, groups) =>
      match prepareResponses g.height g.columns coefficientBlocks g.blockWidth width random raw.1.val groups with
      | none => .pure none
      | some responses =>
        bind (NativeIndexRequest.request (bindBatchResponses parent raw) NativeGoldPcsColumns.label domain count)
          (fun sampled => match sampled with
            | none => .pure none
            | some sample => match NativeGoldPcsDraws.typed g.height count.val sample.draws with
              | none => .pure none
              | some draw => bind (verifyDraws g width responses root draw columns) fun accepted =>
                .pure (if accepted then some sample.transcript else none))

def verifyBoundBatchTranscript (g : Geometry) (width numVars coefficientBlocks left fuel : ℕ)
    (queries : BatchQueries) (claims : BatchClaims) (raw : RawBatchResponses)
    (parent : Transcript) (context root : Digest) (domain count : Usize) (columns : List Column) :
    Program (Option Transcript) :=
  if left > numVars ∨ g.randomCount.val ≠ width * g.rows then .pure none
  else match interpretBatch width numVars queries claims with
    | none => .pure none
    | some checked =>
      bind (batchRandom g fuel (bindBatchQueries parent context root queries claims)) fun status =>
        match status with
        | .suspended _ => .pure none
        | .finished state next =>
          let random := state.values.map fun (value : ℕ) => babyOfValue (value : BabyBear)
          verifyBatchTranscript g coefficientBlocks left checked random raw next domain count root columns

def verifyBatchClaimsTranscript (g : Geometry) (width numVars coefficientBlocks left fuel : ℕ)
    (queries : BatchQueries) (claims : BatchClaims) (raw : RawBatchResponses)
    (parent : Transcript) (context root : Digest) (domain count : Usize) (columns : List Column) :
    Program (Option Transcript) :=
  match interpretBatch width numVars queries claims with
  | none => .pure none
  | some checked =>
    bind (verifyBoundBatchTranscript g width numVars coefficientBlocks left fuel
      queries claims raw parent context root domain count columns) fun result =>
      .pure (if checkBatchClaims left checked claims raw then result else none)

/-- The batch call can now hand the transcript to the next source representative. -/
def verifyFromParametersTranscript (parameters : BatchParameters) (fuel : ℕ)
    (queries : BatchQueries) (claims : BatchClaims) (raw : RawBatchResponses)
    (parent : Transcript) (root : Digest) (columns : List Column) : Program (Option Transcript) :=
  if admitCode parameters.code then
    match NativeBrakedownParameters.build NativeGoldBlockCode.description parameters with
    | none => .pure none
    | some g => .hash (contextInput parameters) fun context =>
      verifyBatchClaimsTranscript g parameters.width.val parameters.numVariables.val parameters.code.messageBlocks.val
        parameters.leftVariables.val fuel queries claims raw parent context root
        parameters.code.blocks parameters.queries columns
  else .pure none

theorem verifyBatchTranscript_run (g : Geometry) (coefficientBlocks left : ℕ) {width : ℕ}
    (queries : List (List (QueryPair width))) (random : List BabyWord) (raw : RawBatchResponses)
    (parent : Transcript) (domain count : Usize) (root : Digest) (columns : List Column) (world : World) :
    let packet := (run (verifyBatchTranscript g coefficientBlocks left queries random raw parent domain count root columns)
      world).run
    (run (verifyBatch g coefficientBlocks left queries random raw parent domain count root columns) world).run =
      (packet.1.isSome, packet.2) := by
  dsimp only
  by_cases bad : g.blocks ≠ 2 ^ g.height ∨ domain.val ≠ g.blocks
  · simp only [verifyBatch, verifyBatchTranscript, ite_eq_left bad]
    rfl
  cases grouped : prepareGroups left queries (raw.2.val.map Subtype.val) with
  | none =>
    simp only [verifyBatch, verifyBatchTranscript, ite_eq_right bad, grouped]
    rfl
  | some pair =>
    obtain ⟨assignments, groups⟩ := pair
    cases prepared : prepareResponses g.height g.columns coefficientBlocks g.blockWidth width random raw.1.val groups with
    | none =>
      simp only [verifyBatch, verifyBatchTranscript, ite_eq_right bad, grouped, prepared]
      rfl
    | some responses =>
      simp only [verifyBatch, verifyBatchTranscript, ite_eq_right bad, grouped, prepared,
        OracleProgram.run_bind, ObservationReplay.run_bind]
      cases (run (NativeIndexRequest.request (bindBatchResponses parent raw)
        NativeGoldPcsColumns.label domain count) world).run.1 with
      | none => rfl
      | some sample =>
        dsimp only
        cases NativeGoldPcsDraws.typed g.height count.val sample.draws with
        | none => rfl
        | some draw =>
          dsimp only
          simp only [OracleProgram.run_bind, ObservationReplay.run_bind]
          cases (run (verifyDraws g width responses root draw columns) world).run.1 <;>
            simp only [ite_true, ite_false, Bool.false_eq_true, CanonicalTranscriptSampler.run_pure, run,
              List.append_nil, Option.isSome_none, Option.isSome_some]

theorem verifyBoundBatchTranscript_run (g : Geometry) (width numVars coefficientBlocks left fuel : ℕ)
    (queries : BatchQueries) (claims : BatchClaims) (raw : RawBatchResponses)
    (parent : Transcript) (context root : Digest) (domain count : Usize) (columns : List Column) (world : World) :
    let packet := (run (verifyBoundBatchTranscript g width numVars coefficientBlocks left fuel queries claims raw
      parent context root domain count columns) world).run
    (run (verifyBoundBatch g width numVars coefficientBlocks left fuel queries claims raw
      parent context root domain count columns) world).run = (packet.1.isSome, packet.2) := by
  dsimp only
  by_cases bad : left > numVars ∨ g.randomCount.val ≠ width * g.rows
  · simp only [verifyBoundBatch, verifyBoundBatchTranscript, ite_eq_left bad]
    rfl
  cases parsed : interpretBatch width numVars queries claims with
  | none =>
    simp only [verifyBoundBatch, verifyBoundBatchTranscript, ite_eq_right bad, parsed]
    rfl
  | some checked =>
    simp only [verifyBoundBatch, verifyBoundBatchTranscript, ite_eq_right bad, parsed,
      OracleProgram.run_bind, ObservationReplay.run_bind]
    cases (run (batchRandom g fuel (bindBatchQueries parent context root queries claims)) world).run.1 with
    | suspended state => rfl
    | finished state next =>
      rw [verifyBatchTranscript_run]

theorem verifyBatchClaimsTranscript_run (g : Geometry) (width numVars coefficientBlocks left fuel : ℕ)
    (queries : BatchQueries) (claims : BatchClaims) (raw : RawBatchResponses)
    (parent : Transcript) (context root : Digest) (domain count : Usize) (columns : List Column) (world : World) :
    let packet := (run (verifyBatchClaimsTranscript g width numVars coefficientBlocks left fuel queries claims raw
      parent context root domain count columns) world).run
    (run (verifyBatchClaims g width numVars coefficientBlocks left fuel queries claims raw
      parent context root domain count columns) world).run = (packet.1.isSome, packet.2) := by
  dsimp only
  cases parsed : interpretBatch width numVars queries claims with
  | none =>
    simp only [verifyBatchClaims, verifyBatchClaimsTranscript, parsed]
    rfl
  | some checked =>
    simp only [verifyBatchClaims, verifyBatchClaimsTranscript, parsed, OracleProgram.run_bind,
      ObservationReplay.run_bind, verifyBoundBatchTranscript_run]
    cases checkBatchClaims left checked claims raw <;> simp only [Bool.and_false, Bool.and_true,
      Bool.false_eq_true, ite_true, ite_false, run, CanonicalTranscriptSampler.run_pure, List.append_nil,
      Option.isSome_none]

theorem verifyFromParametersTranscript_run (parameters : BatchParameters) (fuel : ℕ)
    (queries : BatchQueries) (claims : BatchClaims) (raw : RawBatchResponses)
    (parent : Transcript) (root : Digest) (columns : List Column) (world : World) :
    let packet := (run (verifyFromParametersTranscript parameters fuel queries claims raw parent root columns) world).run
    (run (verifyFromParameters parameters fuel queries claims raw parent root columns) world).run =
      (packet.1.isSome, packet.2) := by
  dsimp only
  by_cases admitted : admitCode parameters.code = true
  · cases built : NativeBrakedownParameters.build NativeGoldBlockCode.description parameters with
    | none =>
      simp only [verifyFromParameters, verifyFromParametersTranscript, ite_eq_left admitted, built]
      rfl
    | some g =>
      simp only [verifyFromParameters, verifyFromParametersTranscript, ite_eq_left admitted, built,
        run, ObservationReplay.hash, ObservationReplay.run_bind, WriterT.run_mk, List.singleton_append]
      rw [verifyBatchClaimsTranscript_run]
  · simp only [verifyFromParameters, verifyFromParametersTranscript, ite_eq_right admitted]
    rfl

private theorem verifyBatchTranscript_withoutKeySwitch (g : Geometry) (coefficientBlocks left : ℕ) {width : ℕ}
    (queries : List (List (QueryPair width))) (random : List BabyWord) (raw : RawBatchResponses)
    (parent : Transcript) (domain count : Usize) (root : Digest) (columns : List Column) (world : World)
    (next : Transcript)
    (fits : (NativeBabyBearColumnChecks.batchResponsesCodec.encode raw).length < TranscriptFrame.lengthLimit)
    (accepted : (run (verifyBatchTranscript g coefficientBlocks left queries random raw parent domain count root columns)
      world).run.1 = some next) :
    ExtendsWithoutKeySwitch parent next := by
  unfold verifyBatchTranscript at accepted
  split at accepted
  · contradiction
  split at accepted
  · contradiction
  split at accepted
  · contradiction
  simp only [OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
  split at accepted
  · contradiction
  next sample sampled =>
    split at accepted
    · contradiction
    · simp only [OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
      split at accepted
      · change some sample.transcript = some next at accepted
        rw [← Option.some.inj accepted]
        have response : ExtendsWithoutKeySwitch parent (bindBatchResponses parent raw) :=
          babyBear_append_withoutKeySwitch parent (utf8 "mw batch linear responses") _
            (by decide +kernel) fits (by decide +kernel)
        exact response.trans (babyBearIndex_accepted_withoutKeySwitch (bindBatchResponses parent raw)
          NativeGoldPcsColumns.label domain count world sample (by decide +kernel) sampled)
      · contradiction

/-- Successful parameterized batch openings preserve framing and the
trusted profile through the field receipt and atomic index response. -/
theorem verifyFromParametersTranscript_withoutKeySwitch (parameters : BatchParameters) (fuel : ℕ)
    (queries : BatchQueries) (claims : BatchClaims) (raw : RawBatchResponses)
    (parent : Transcript) (root : Digest) (columns : List Column) (world : World) (next : Transcript)
    (batchFits : ∀ context, (NativeBabyBearBatchRoot.frame context root queries claims).message.length <
      TranscriptFrame.lengthLimit)
    (responseFits : (NativeBabyBearColumnChecks.batchResponsesCodec.encode raw).length < TranscriptFrame.lengthLimit)
    (accepted : (run (verifyFromParametersTranscript parameters fuel queries claims raw parent root columns) world).run.1 =
      some next) :
    ExtendsWithoutKeySwitch parent next := by
  unfold verifyFromParametersTranscript at accepted
  split at accepted
  · split at accepted
    · contradiction
    next g built =>
      simp only [run, ObservationReplay.hash, ObservationReplay.run_bind, WriterT.run_mk] at accepted
      let context := InputIndexedOracle.sha512 world (contextInput parameters)
      let bound := bindBatchQueries parent context root queries claims
      unfold verifyBatchClaimsTranscript at accepted
      split at accepted
      · contradiction
      next checked parsed =>
        simp only [OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
        split at accepted
        · unfold verifyBoundBatchTranscript at accepted
          split at accepted
          · contradiction
          · rw [parsed] at accepted
            simp only [OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
            split at accepted
            · contradiction
            next state collected finished =>
              have binding : ExtendsWithoutKeySwitch parent bound :=
                babyBear_append_withoutKeySwitch parent (utf8 "mw batched row-code v1") _
                  (by decide +kernel) (batchFits context) (by decide +kernel)
              have field := babyBearPrime_finished_withoutKeySwitch world fuel bound
                (utf8 "mw batch random linear test") g.randomCount state collected (by decide +kernel) finished
              exact (binding.trans field).trans (verifyBatchTranscript_withoutKeySwitch g _ _ checked _ raw
                collected _ _ root columns world next responseFits accepted)
        · contradiction
  · contradiction

theorem verifyFromParametersTranscript_extends (parameters : BatchParameters) (fuel : ℕ)
    (queries : BatchQueries) (claims : BatchClaims) (raw : RawBatchResponses)
    (parent : Transcript) (root : Digest) (columns : List Column) (world : World) (next : Transcript)
    (batchFits : ∀ context, (NativeBabyBearBatchRoot.frame context root queries claims).message.length <
      TranscriptFrame.lengthLimit)
    (responseFits : (NativeBabyBearColumnChecks.batchResponsesCodec.encode raw).length < TranscriptFrame.lengthLimit)
    (accepted : (run (verifyFromParametersTranscript parameters fuel queries claims raw parent root columns) world).run.1 =
      some next) :
    NativeTranscriptExtension.Extends parent next :=
  (verifyFromParametersTranscript_withoutKeySwitch parameters fuel queries claims raw parent root columns world next
    batchFits responseFits accepted).extends

theorem columnKeyBudget (parameters : BatchParameters) (fuel : ℕ)
    (queries : BatchQueries) (claims : BatchClaims) (raw : RawBatchResponses)
    (parent : Transcript) (root : Digest) (columns : List Column) (world : World)
    (framed : NativeTranscriptFraming.Framed parent)
    (batchFits : ∀ context, (NativeBabyBearBatchRoot.frame context root queries claims).message.length <
      TranscriptFrame.lengthLimit)
    (responseFits : (NativeBabyBearColumnChecks.batchResponsesCodec.encode raw).length < TranscriptFrame.lengthLimit) :
    NativeBabyBearSingleIndexCut.ColumnKeyBudget
      (verifyFromParametersTranscript parameters fuel queries claims raw parent root columns) world 0 := by
  obtain ⟨before, encoded, valid⟩ := framed
  obtain ⟨keys, card, covers⟩ := NativeBabyBearSingleIndexCut.ColumnKeyBudget.batch
    parameters fuel queries claims raw parent root columns before encoded valid batchFits responseFits world
  refine ⟨keys, card, ?_⟩
  intro input quote offset bytes parsed positive observed
  apply covers input quote offset bytes parsed positive
  rw [verifyFromParametersTranscript_run]
  exact observed

open ClosedByteMachineBabyBearFieldWork (OpeningKeyBudget roleGeometry roleRate) in
/-- Returning the transcript preserves the calibrated field charge. -/
theorem openingKeyBudget (parameters : BatchParameters) (fuel : ℕ)
    (role : NativeBrakedownCalibration.Role)
    (built : NativeBrakedownParameters.build NativeGoldBlockCode.description parameters = some (roleGeometry role))
    (queries : BatchQueries) (claims : BatchClaims) (raw : RawBatchResponses)
    (parent : Transcript) (root : Digest) (columns : List Column) (world : World)
    (framed : NativeTranscriptFraming.Framed parent)
    (batchFits : ∀ context, (NativeBabyBearBatchRoot.frame context root queries claims).message.length <
      TranscriptFrame.lengthLimit)
    (responseFits : (NativeBabyBearColumnChecks.batchResponsesCodec.encode raw).length < TranscriptFrame.lengthLimit) :
    OpeningKeyBudget parent.profile
      (verifyFromParametersTranscript parameters fuel queries claims raw parent root columns)
      world (roleRate role) := by
  obtain ⟨keys, weight, covers⟩ := OpeningKeyBudget.batch parameters fuel role built queries claims raw
    parent root columns framed batchFits responseFits world
  refine ⟨keys, weight, ?_⟩
  intro request offset bytes decoded positive observed
  apply covers request offset bytes decoded positive
  rw [verifyFromParametersTranscript_run]
  exact observed

theorem batchIndexKeyBudget (parameters : BatchParameters) (fuel : ℕ)
    (queries : BatchQueries) (claims : BatchClaims) (raw : RawBatchResponses)
    (parent : Transcript) (root : Digest) (columns : List Column) (world : World)
    (framed : NativeTranscriptFraming.Framed parent)
    (batchFits : ∀ context, (NativeBabyBearBatchRoot.frame context root queries claims).message.length <
      TranscriptFrame.lengthLimit)
    (responseFits : (NativeBabyBearColumnChecks.batchResponsesCodec.encode raw).length < TranscriptFrame.lengthLimit) :
    NativeBabyBearBatchIndexKey.KeyBudget
      (verifyFromParametersTranscript parameters fuel queries claims raw parent root columns) world 1 := by
  obtain ⟨before, encoded, valid⟩ := framed
  obtain ⟨keys, card, covers⟩ := NativeBabyBearBatchIndexKey.KeyBudget.batch
    parameters fuel queries claims raw parent root columns before encoded valid batchFits responseFits world
  refine ⟨keys, card, ?_⟩
  intro input quote offset bytes parsed positive observed
  apply covers input quote offset bytes parsed positive
  rw [verifyFromParametersTranscript_run]
  exact observed

theorem acceptedBatch_fieldBeforeIndex (parameters : BatchParameters) (fuel : ℕ)
    (queries : BatchQueries) (claims : BatchClaims) (raw : RawBatchResponses)
    (parent : Transcript) (root : Digest) (columns : List Column) (world : World) (next : Transcript)
    (framed : NativeTranscriptFraming.Framed parent)
    (batchFits : ∀ context, (NativeBabyBearBatchRoot.frame context root queries claims).message.length <
      TranscriptFrame.lengthLimit)
    (responseFits : (NativeBabyBearColumnChecks.batchResponsesCodec.encode raw).length < TranscriptFrame.lengthLimit)
    (accepted : (run (verifyFromParametersTranscript parameters fuel queries claims raw parent root columns) world).run.1 =
      some next) :
    NativeBabyBearBatchIndexKey.FieldBeforeIndex
      (run (verifyFromParametersTranscript parameters fuel queries claims raw parent root columns) world).run.2 := by
  have bridge := verifyFromParametersTranscript_run parameters fuel queries claims raw parent root columns world
  have checked := congrArg Prod.fst bridge
  change (run (verifyFromParameters parameters fuel queries claims raw parent root columns) world).run.1 =
    (run (verifyFromParametersTranscript parameters fuel queries claims raw parent root columns) world).run.1.isSome at checked
  rw [accepted, Option.isSome_some] at checked
  obtain ⟨before, encoded, valid⟩ := framed
  have order := NativeBabyBearBatchIndexKey.accepted_batch_fieldBeforeIndex parameters fuel queries claims raw parent
    root columns world before encoded valid batchFits responseFits checked
  rw [verifyFromParametersTranscript_run] at order
  exact order

open NativeDeferredOpeningBatch (State usedGroups sealBatch groupQueries groupValues)
open NativeBabyBearSingleIndexCut (ColumnKeyBudget)
open InputIndexedOracle (Input)

/-- The proof provides only a response and its authenticated columns.
The source, query, and claim still come from the verifier's registry. -/
structure SourceOpening where
  responses : RawBatchResponses
  columns : List Column

def readCanonical {A : Type} (codec : NativePrefixCodec.Codec A) (input : Input) : Option A := do
  let (value, remaining) ← codec.read input
  if remaining = [] ∧ codec.encode value = input then some value else none

def sourceQueries (state : State) (group : Fin (NativeSourceRegistry.groupCount state.sources)) : Option BatchQueries :=
  readCanonical NativeBabyBearColumnChecks.batchQueriesCodec
    ((NativePrefixCodec.vector NativeGoldPcsWire.queryCodec).encode (groupQueries state group))

def sourceClaims (state : State) (group : Fin (NativeSourceRegistry.groupCount state.sources)) : Option BatchClaims :=
  readCanonical NativeBabyBearColumnChecks.batchClaimsCodec
    ((NativePrefixCodec.vector NativeLookupRequestWire.rowCodec).encode (groupValues state group))

open NativeBabyBearBatchRoot (wireVector wireQuery wireRow)
open NativeBabyBearColumnChecks (RawQuery)
open NativeBabyBearColumnAuthentication (Row)

private theorem readCanonical_encoding {A : Type} (codec : NativePrefixCodec.Codec A)
    (input : Input) (value : A) (decoded : readCanonical codec input = some value) :
    codec.encode value = input :=
  NativeExactCodec.read_sound codec input value decoded

private theorem wireQueries_encoding (queries : BatchQueries) :
    (NativePrefixCodec.vector NativeGoldPcsWire.queryCodec).encode (wireVector wireQuery queries) =
      NativeBabyBearColumnChecks.batchQueriesCodec.encode queries := by
  simp only [NativePrefixCodec.vector, wireVector, NativeBabyBearColumnChecks.batchQueriesCodec,
    List.length_map, List.flatMap_map, NativeBabyBearBatchRoot.wireQuery_encode]

private theorem wireClaims_encoding (claims : BatchClaims) :
    (NativePrefixCodec.vector NativeLookupRequestWire.rowCodec).encode (wireVector wireRow claims) =
      NativeBabyBearColumnChecks.batchClaimsCodec.encode claims := by
  simp only [NativePrefixCodec.vector, wireVector, NativeBabyBearColumnChecks.batchClaimsCodec,
    List.length_map, List.flatMap_map, NativeBabyBearBatchRoot.wireRow_encode]

/-- The batch codecs preserve the common registry ordinal of the query and claim. -/
theorem sourceBatch_entry_ordinal (state : State)
    (group : Fin (NativeSourceRegistry.groupCount state.sources))
    (entry : NativeDeferredOpeningBatch.Claim state.sources)
    (member : entry ∈ NativeDeferredOpeningBatch.groupClaims state group)
    (queries : BatchQueries) (claims : BatchClaims)
    (gotQueries : sourceQueries state group = some queries)
    (gotClaims : sourceClaims state group = some claims) :
    ∃ ordinal : ℕ, (queries.val[ordinal]?).map wireQuery = some entry.query ∧
      (claims.val[ordinal]?).map wireRow = some entry.values := by
  have queryVector : wireVector wireQuery queries = groupQueries state group := by
    apply (NativePrefixCodec.vector NativeGoldPcsWire.queryCodec).encode_injective
    rw [wireQueries_encoding]
    exact readCanonical_encoding _ _ _ gotQueries
  have claimVector : wireVector wireRow claims = groupValues state group := by
    apply (NativePrefixCodec.vector NativeLookupRequestWire.rowCodec).encode_injective
    rw [wireClaims_encoding]
    exact readCanonical_encoding _ _ _ gotClaims
  obtain ⟨ordinal, atEntry⟩ := List.mem_iff_getElem?.mp member
  have query := congrArg (fun (batch : NativePrefixCodec.Vector NativeGoldPcsWire.Query) => batch.val[ordinal]?) queryVector
  have claim := congrArg (fun (batch : NativePrefixCodec.Vector NativeLookupRequestWire.Row) => batch.val[ordinal]?) claimVector
  refine ⟨ordinal, ?_⟩
  simpa only [wireVector, groupQueries, groupValues, List.getElem?_map, atEntry, Option.map_some] using
    And.intro query claim

theorem sourceBatch_native_entry_ordinal (state : State)
    (group : Fin (NativeSourceRegistry.groupCount state.sources))
    (entry : NativeDeferredOpeningBatch.Claim state.sources)
    (member : entry ∈ NativeDeferredOpeningBatch.groupClaims state group)
    (queries : BatchQueries) (claims : BatchClaims)
    (gotQueries : sourceQueries state group = some queries)
    (gotClaims : sourceClaims state group = some claims)
    (query : RawQuery) (claim : Row)
    (queryEq : entry.query = wireQuery query) (claimEq : entry.values = wireRow claim) :
    ∃ ordinal : ℕ, queries.val[ordinal]? = some query ∧ claims.val[ordinal]? = some claim := by
  have queryInj : Function.Injective wireQuery := by
    intro left right same
    have bytes := congrArg NativeGoldPcsWire.queryCodec.encode same
    rw [NativeBabyBearBatchRoot.wireQuery_encode, NativeBabyBearBatchRoot.wireQuery_encode] at bytes
    exact (NativePrefixCodec.vector (NativePrefixCodec.product NativeBabyBearColumnChecks.rawMatrixCodec
      NativeBabyBearColumnChecks.rawMatrixCodec)).encode_injective bytes
  have claimInj : Function.Injective wireRow := by
    intro left right same
    have bytes := congrArg NativeLookupRequestWire.rowCodec.encode same
    rw [NativeBabyBearBatchRoot.wireRow_encode, NativeBabyBearBatchRoot.wireRow_encode] at bytes
    exact NativeBabyBearColumnAuthentication.rowCodec.encode_injective bytes
  obtain ⟨ordinal, foundQuery, foundClaim⟩ :=
    sourceBatch_entry_ordinal state group entry member queries claims gotQueries gotClaims
  rw [queryEq] at foundQuery
  rw [claimEq] at foundClaim
  refine ⟨ordinal, ?_, ?_⟩
  · cases actual : queries.val[ordinal]? with
    | none => simp [actual] at foundQuery
    | some found => exact congrArg some (queryInj (Option.some.inj (by simpa only [actual, Option.map_some] using foundQuery)))
  · cases actual : claims.val[ordinal]? with
    | none => simp [actual] at foundClaim
    | some found => exact congrArg some (claimInj (Option.some.inj (by simpa only [actual, Option.map_some] using foundClaim)))

private theorem getElem?_of_mapM {A B : Type} (read : A → Option B) (input : List A) (output : List B)
    (decoded : input.mapM read = some output) (ordinal : ℕ) (value : A) (found : input[ordinal]? = some value) :
    ∃ checked, output[ordinal]? = some checked ∧ read value = some checked := by
  induction input generalizing output ordinal with
  | nil => simp at found
  | cons head rest ih =>
    simp only [List.mapM_cons] at decoded
    obtain ⟨first, readFirst, decoded⟩ := Option.bind_eq_some_iff.mp decoded
    obtain ⟨later, readLater, equal⟩ := Option.bind_eq_some_iff.mp decoded
    cases Option.some.inj equal
    cases ordinal with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at found
      subst value
      exact ⟨first, rfl, readFirst⟩
    | succ ordinal =>
      exact ih later readLater ordinal (by simpa only [List.getElem?_cons_succ] using found)

theorem interpretBatch_query_at (width numVars : ℕ) (queries : BatchQueries) (claims : BatchClaims)
    (checked : List (List (QueryPair width)))
    (interpreted : interpretBatch width numVars queries claims = some checked) (ordinal : ℕ)
    (query : RawQuery) (atQuery : queries.val[ordinal]? = some query) :
    ∃ position : Fin checked.length, position.val = ordinal ∧ query.val.length = numVars ∧
      query.val.mapM (NativeBabyBearColumnChecks.interpretPair width) = some (checked.get position) := by
  unfold interpretBatch at interpreted
  split at interpreted
  · contradiction
  · obtain ⟨value, found, decoded⟩ := getElem?_of_mapM _ _ _ interpreted ordinal query atQuery
    obtain ⟨inside, equal⟩ := List.getElem?_eq_some_iff.mp found
    refine ⟨⟨ordinal, inside⟩, rfl, ?_⟩
    split at decoded
    · rename_i length
      exact ⟨length, by change _ = some checked[ordinal]; rw [equal]; exact decoded⟩
    · contradiction

def sourceRoot (state : State) (group : Fin (NativeSourceRegistry.groupCount state.sources)) : Digest :=
  (state.sources.val.get (NativeSourceRegistry.representative state.sources group)).2

/-- Dispatch one native batch per used representative, in registry order.
An unsuccessful call prevents further representative dispatch. -/
def verifySourceLoop (state : State) (parameters : Fin state.sources.val.length → BatchParameters) (fuel : ℕ) :
    List (Fin (NativeSourceRegistry.groupCount state.sources)) → List SourceOpening → Transcript →
      Program (Option Transcript)
  | [], [], parent => .pure (some parent)
  | group :: rest, opening :: openings, parent =>
    match sourceQueries state group, sourceClaims state group with
    | some queries, some claims =>
      bind (verifyFromParametersTranscript (parameters (NativeSourceRegistry.representative state.sources group))
        fuel queries claims opening.responses parent (sourceRoot state group) opening.columns)
        (fun result => result.elim (.pure none) (verifySourceLoop state parameters fuel rest openings))
    | _, _ => .pure none
  | _, _, _ => .pure none

/-- Check the proof packet count and append the canonical seal before
dispatching only the registry groups with at least one claim. -/
def verifySourceRegistry (state : State) (parameters : Fin state.sources.val.length → BatchParameters)
    (fuel : ℕ) (openings : List SourceOpening) : Program (Option Transcript) :=
  let sealed := sealBatch state openings.length
  match sealed.2 with
  | .error _ => .pure none
  | .ok () => verifySourceLoop state parameters fuel (usedGroups state) openings sealed.1.parent

def SourceFramesFit (state : State) (openings : List SourceOpening) : Prop :=
  ∀ group queries claims opening, opening ∈ openings →
    sourceQueries state group = some queries → sourceClaims state group = some claims →
    (∀ context, (NativeBabyBearBatchRoot.frame context (sourceRoot state group) queries claims).message.length <
      TranscriptFrame.lengthLimit) ∧
    (NativeBabyBearColumnChecks.batchResponsesCodec.encode opening.responses).length < TranscriptFrame.lengthLimit

theorem sourceLoop_columnKeyBudget (state : State) (parameters : Fin state.sources.val.length → BatchParameters)
    (fuel : ℕ) (groups : List (Fin (NativeSourceRegistry.groupCount state.sources)))
    (openings : List SourceOpening) (fits : SourceFramesFit state openings)
    (parent : Transcript) (framed : NativeTranscriptFraming.Framed parent) (world : World) :
    ColumnKeyBudget (verifySourceLoop state parameters fuel groups openings parent) world 0 := by
  induction groups generalizing openings parent with
  | nil =>
    cases openings with
    | nil => exact ColumnKeyBudget.pure (some parent) world 0
    | cons => exact ColumnKeyBudget.pure none world 0
  | cons group rest ih =>
    cases openings with
    | nil => exact ColumnKeyBudget.pure none world 0
    | cons opening openings =>
      cases queries : sourceQueries state group with
      | none =>
        simp only [verifySourceLoop, queries]
        exact ColumnKeyBudget.pure none world 0
      | some query =>
        cases claims : sourceClaims state group with
        | none =>
          simp only [verifySourceLoop, queries, claims]
          exact ColumnKeyBudget.pure none world 0
        | some claim =>
          simp only [verifySourceLoop, queries, claims]
          let params := parameters (NativeSourceRegistry.representative state.sources group)
          let first := verifyFromParametersTranscript params fuel query claim opening.responses parent
            (sourceRoot state group) opening.columns
          obtain ⟨queryFits, responseFits⟩ := fits group query claim opening List.mem_cons_self queries claims
          apply ColumnKeyBudget.bind first _ world 0 0
          · exact columnKeyBudget params fuel query claim opening.responses parent (sourceRoot state group)
              opening.columns world framed queryFits responseFits
          · cases result : (run first world).run.1 with
            | none => exact ColumnKeyBudget.pure none world 0
            | some next =>
              have extended := verifyFromParametersTranscript_extends params fuel query claim opening.responses
                parent (sourceRoot state group) opening.columns world next queryFits responseFits result
              exact ih openings (fun group query claim item member => fits group query claim item
                (List.mem_cons_of_mem _ member)) next (NativeTranscriptFraming.of_extension framed extended)

theorem seal_withoutKeySwitch (state : State) (packets : ℕ)
    (accepted : (sealBatch state packets).2 = .ok ()) :
    ExtendsWithoutKeySwitch state.parent (sealBatch state packets).1.parent := by
  obtain ⟨_, _, fits, sealed⟩ := NativeDeferredOpeningBatch.seal_spec state packets accepted
  rw [sealed]
  apply babyBear_append_withoutKeySwitch
  · decide +kernel
  · rw [List.length_append]
    have claims := NativeUsizeMessage.encode_length ⟨state.claims.val.length, state.claims.property⟩
    have groups := NativeUsizeMessage.encode_length ⟨(usedGroups state).length, fits⟩
    have limit : 18 < TranscriptFrame.lengthLimit := by decide +kernel
    omega
  · decide +kernel

theorem seal_extends (state : State) (packets : ℕ)
    (accepted : (sealBatch state packets).2 = .ok ()) :
    NativeTranscriptExtension.Extends state.parent (sealBatch state packets).1.parent :=
  (seal_withoutKeySwitch state packets accepted).extends

theorem sourceRegistry_columnKeyBudget (state : State) (parameters : Fin state.sources.val.length → BatchParameters)
    (fuel : ℕ) (openings : List SourceOpening) (fits : SourceFramesFit state openings)
    (framed : NativeTranscriptFraming.Framed state.parent) (world : World) :
    ColumnKeyBudget (verifySourceRegistry state parameters fuel openings) world 0 := by
  unfold verifySourceRegistry
  dsimp only
  cases sealed : (sealBatch state openings.length).2 with
  | error reason => exact ColumnKeyBudget.pure none world 0
  | ok value =>
    cases value
    exact sourceLoop_columnKeyBudget state parameters fuel (usedGroups state) openings fits
      (sealBatch state openings.length).1.parent (NativeTranscriptFraming.of_extension framed (seal_extends state openings.length sealed)) world

open NativeBabyBearBatchIndexKey (KeyBudget)

open ClosedByteMachineBabyBearFieldWork (OpeningKeyBudget roleGeometry roleRate) in
/-- Each reached source group contributes at most one calibrated field
request, including when the batch rejects or the collector suspends. -/
theorem sourceLoop_openingKeyBudget (state : State)
    (parameters : Fin state.sources.val.length → BatchParameters)
    (role : NativeBrakedownCalibration.Role)
    (built : ∀ index, NativeBrakedownParameters.build NativeGoldBlockCode.description (parameters index) =
      some (roleGeometry role))
    (fuel : ℕ) (groups : List (Fin (NativeSourceRegistry.groupCount state.sources)))
    (openings : List SourceOpening) (fits : SourceFramesFit state openings)
    (parent : Transcript) (framed : NativeTranscriptFraming.Framed parent) (world : World) :
    OpeningKeyBudget parent.profile (verifySourceLoop state parameters fuel groups openings parent) world
      ((groups.length : ENNReal) * roleRate role) := by
  induction groups generalizing openings parent with
  | nil =>
    cases openings with
    | nil => exact OpeningKeyBudget.pure parent.profile (some parent) world _
    | cons => exact OpeningKeyBudget.pure parent.profile none world _
  | cons group rest ih =>
    cases openings with
    | nil => exact OpeningKeyBudget.pure parent.profile none world _
    | cons opening openings =>
      cases queries : sourceQueries state group with
      | none =>
        simp only [verifySourceLoop, queries]
        exact OpeningKeyBudget.pure parent.profile none world _
      | some query =>
        cases claims : sourceClaims state group with
        | none =>
          simp only [verifySourceLoop, queries, claims]
          exact OpeningKeyBudget.pure parent.profile none world _
        | some claim =>
          simp only [verifySourceLoop, queries, claims]
          let representative := NativeSourceRegistry.representative state.sources group
          let params := parameters representative
          let first := verifyFromParametersTranscript params fuel query claim opening.responses parent
            (sourceRoot state group) opening.columns
          obtain ⟨queryFits, responseFits⟩ := fits group query claim opening List.mem_cons_self queries claims
          rw [List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm]
          apply OpeningKeyBudget.bind parent.profile world first _ (roleRate role) ((rest.length : ENNReal) * roleRate role)
          · exact openingKeyBudget params fuel role (built representative) query claim opening.responses parent
              (sourceRoot state group) opening.columns world framed queryFits responseFits
          · cases result : (run first world).run.1 with
            | none => exact OpeningKeyBudget.pure parent.profile none world _
            | some next =>
              have extended := verifyFromParametersTranscript_extends params fuel query claim opening.responses
                parent (sourceRoot state group) opening.columns world next queryFits responseFits result
              have coverage := ih openings (fun group query claim item member => fits group query claim item
                (List.mem_cons_of_mem _ member)) next (NativeTranscriptFraming.of_extension framed extended)
              obtain ⟨_, _, _, profileEq⟩ := extended
              rw [profileEq] at coverage
              exact coverage

open ClosedByteMachineBabyBearFieldWork (OpeningKeyBudget roleGeometry roleRate) in
theorem sourceRegistry_openingKeyBudget (state : State)
    (parameters : Fin state.sources.val.length → BatchParameters)
    (role : NativeBrakedownCalibration.Role)
    (built : ∀ index, NativeBrakedownParameters.build NativeGoldBlockCode.description (parameters index) =
      some (roleGeometry role))
    (fuel : ℕ) (openings : List SourceOpening) (fits : SourceFramesFit state openings)
    (framed : NativeTranscriptFraming.Framed state.parent) (world : World) :
    OpeningKeyBudget state.parent.profile (verifySourceRegistry state parameters fuel openings) world
      (((usedGroups state).length : ENNReal) * roleRate role) := by
  unfold verifySourceRegistry
  dsimp only
  cases sealed : (sealBatch state openings.length).2 with
  | error reason => exact OpeningKeyBudget.pure state.parent.profile none world _
  | ok value =>
    cases value
    have extended := seal_extends state openings.length sealed
    have covered := sourceLoop_openingKeyBudget state parameters role built fuel (usedGroups state) openings fits
      (sealBatch state openings.length).1.parent (NativeTranscriptFraming.of_extension framed extended) world
    obtain ⟨_, _, _, profileEq⟩ := extended
    rw [profileEq] at covered
    exact covered

theorem sourceLoop_batchIndexKeyBudget (state : State) (parameters : Fin state.sources.val.length → BatchParameters)
    (fuel : ℕ) (groups : List (Fin (NativeSourceRegistry.groupCount state.sources)))
    (openings : List SourceOpening) (fits : SourceFramesFit state openings)
    (parent : Transcript) (framed : NativeTranscriptFraming.Framed parent) (world : World) :
    KeyBudget (verifySourceLoop state parameters fuel groups openings parent) world groups.length := by
  induction groups generalizing openings parent with
  | nil =>
    cases openings with
    | nil => exact KeyBudget.pure (some parent) world _
    | cons => exact KeyBudget.pure none world _
  | cons group rest ih =>
    cases openings with
    | nil => exact KeyBudget.pure none world _
    | cons opening openings =>
      cases queries : sourceQueries state group with
      | none =>
        simp only [verifySourceLoop, queries]
        exact KeyBudget.pure none world _
      | some query =>
        cases claims : sourceClaims state group with
        | none =>
          simp only [verifySourceLoop, queries, claims]
          exact KeyBudget.pure none world _
        | some claim =>
          simp only [verifySourceLoop, queries, claims]
          let params := parameters (NativeSourceRegistry.representative state.sources group)
          let first := verifyFromParametersTranscript params fuel query claim opening.responses parent
            (sourceRoot state group) opening.columns
          obtain ⟨queryFits, responseFits⟩ := fits group query claim opening List.mem_cons_self queries claims
          rw [List.length_cons, Nat.add_comm]
          apply KeyBudget.bind first _ world 1 rest.length
          · exact batchIndexKeyBudget params fuel query claim opening.responses parent (sourceRoot state group)
              opening.columns world framed queryFits responseFits
          · cases result : (run first world).run.1 with
            | none => exact KeyBudget.pure none world _
            | some next =>
              have extended := verifyFromParametersTranscript_extends params fuel query claim opening.responses
                parent (sourceRoot state group) opening.columns world next queryFits responseFits result
              exact ih openings (fun group query claim item member => fits group query claim item
                (List.mem_cons_of_mem _ member)) next (NativeTranscriptFraming.of_extension framed extended)

theorem sourceRegistry_batchIndexKeyBudget (state : State) (parameters : Fin state.sources.val.length → BatchParameters)
    (fuel : ℕ) (openings : List SourceOpening) (fits : SourceFramesFit state openings)
    (framed : NativeTranscriptFraming.Framed state.parent) (world : World) :
    KeyBudget (verifySourceRegistry state parameters fuel openings) world (usedGroups state).length := by
  unfold verifySourceRegistry
  dsimp only
  cases sealed : (sealBatch state openings.length).2 with
  | error reason => exact KeyBudget.pure none world (usedGroups state).length
  | ok value =>
    cases value
    exact sourceLoop_batchIndexKeyBudget state parameters fuel (usedGroups state) openings fits
      (sealBatch state openings.length).1.parent (NativeTranscriptFraming.of_extension framed (seal_extends state openings.length sealed)) world

open NativeBabyBearBatchIndexKey (FieldBeforeIndex fieldBeforeIndex_bind)

theorem acceptedSourceLoop_fieldBeforeIndex (state : State) (parameters : Fin state.sources.val.length → BatchParameters)
    (fuel : ℕ) (groups : List (Fin (NativeSourceRegistry.groupCount state.sources)))
    (openings : List SourceOpening) (fits : SourceFramesFit state openings)
    (parent : Transcript) (framed : NativeTranscriptFraming.Framed parent) (world : World) (next : Transcript)
    (accepted : (run (verifySourceLoop state parameters fuel groups openings parent) world).run.1 = some next) :
    FieldBeforeIndex (run (verifySourceLoop state parameters fuel groups openings parent) world).run.2 := by
  induction groups generalizing openings parent with
  | nil =>
    apply FieldBeforeIndex.of_noIndex
    cases openings <;> intro input offset values quote parsed positive observed <;> exact List.not_mem_nil observed
  | cons group rest ih =>
    cases openings with
    | nil => contradiction
    | cons opening openings =>
      cases queries : sourceQueries state group with
      | none =>
        simp only [verifySourceLoop, queries] at accepted
        contradiction
      | some query =>
        cases claims : sourceClaims state group with
        | none =>
          simp only [verifySourceLoop, queries, claims] at accepted
          contradiction
        | some claim =>
          simp only [verifySourceLoop, queries, claims] at accepted ⊢
          let params := parameters (NativeSourceRegistry.representative state.sources group)
          let first := verifyFromParametersTranscript params fuel query claim opening.responses parent
            (sourceRoot state group) opening.columns
          obtain ⟨queryFits, responseFits⟩ := fits group query claim opening List.mem_cons_self queries claims
          rw [OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
          change (run (((run first world).run.1).elim (.pure none) _) world).run.1 = some next at accepted
          cases result : (run first world).run.1 with
          | none => rw [result] at accepted; contradiction
          | some current =>
            rw [result, Option.elim_some] at accepted
            apply fieldBeforeIndex_bind first _ world
              (acceptedBatch_fieldBeforeIndex params fuel query claim opening.responses parent
                (sourceRoot state group) opening.columns world current framed queryFits responseFits result)
            rw [result, Option.elim_some]
            have extended := verifyFromParametersTranscript_extends params fuel query claim opening.responses
              parent (sourceRoot state group) opening.columns world current queryFits responseFits result
            exact ih openings (fun group query claim item present => fits group query claim item
              (List.mem_cons_of_mem _ present)) current (NativeTranscriptFraming.of_extension framed extended) accepted

theorem acceptedSourceRegistry_fieldBeforeIndex (state : State)
    (parameters : Fin state.sources.val.length → BatchParameters) (fuel : ℕ)
    (openings : List SourceOpening) (fits : SourceFramesFit state openings)
    (framed : NativeTranscriptFraming.Framed state.parent) (world : World) (next : Transcript)
    (accepted : (run (verifySourceRegistry state parameters fuel openings) world).run.1 = some next) :
    FieldBeforeIndex (run (verifySourceRegistry state parameters fuel openings) world).run.2 := by
  unfold verifySourceRegistry at accepted ⊢
  dsimp only at accepted ⊢
  cases sealed : (sealBatch state openings.length).2 with
  | error reason => rw [sealed] at accepted; contradiction
  | ok value =>
    cases value
    rw [sealed] at accepted
    exact acceptedSourceLoop_fieldBeforeIndex state parameters fuel (usedGroups state) openings fits
      (sealBatch state openings.length).1.parent
      (NativeTranscriptFraming.of_extension framed (seal_extends state openings.length sealed)) world next accepted

theorem verifySourceRegistry_wrong_count (state : State) (parameters : Fin state.sources.val.length → BatchParameters)
    (fuel : ℕ) (openings : List SourceOpening)
    (wrong : openings.length ≠ (usedGroups state).length) :
    verifySourceRegistry state parameters fuel openings = .pure none := by
  simp only [verifySourceRegistry, NativeDeferredOpeningBatch.packetCount_rejected state openings.length wrong]

/-- The source packet count bounds the batch index keys even when sealing rejects. -/
theorem sourceRegistry_batchIndexKeyBudget_packets (state : State)
    (parameters : Fin state.sources.val.length → BatchParameters) (fuel : ℕ)
    (openings : List SourceOpening) (fits : SourceFramesFit state openings)
    (framed : NativeTranscriptFraming.Framed state.parent) (world : World) :
    KeyBudget (verifySourceRegistry state parameters fuel openings) world openings.length := by
  by_cases same : openings.length = (usedGroups state).length
  · rw [same]
    exact sourceRegistry_batchIndexKeyBudget state parameters fuel openings fits framed world
  · rw [verifySourceRegistry_wrong_count state parameters fuel openings same]
    exact KeyBudget.pure none world _

private theorem usedGroups_length_le (state : State) :
    (usedGroups state).length ≤ state.sources.val.length := by
  refine (Nat.le_trans ?_ (NativeDeferredOpeningBatch.groupCount_le state.sources))
  unfold usedGroups
  simpa only [List.length_finRange] using List.length_filter_le
    (fun group => !(NativeDeferredOpeningBatch.groupClaims state group).isEmpty)
    (List.finRange (NativeSourceRegistry.groupCount state.sources))

open ClosedByteMachineBabyBearFieldWork (OpeningKeyBudget roleGeometry roleRate) in
theorem sourceRegistry_openingKeyBudget_min (state : State)
    (parameters : Fin state.sources.val.length → BatchParameters)
    (role : NativeBrakedownCalibration.Role)
    (built : ∀ index, NativeBrakedownParameters.build NativeGoldBlockCode.description (parameters index) =
      some (roleGeometry role))
    (fuel : ℕ) (openings : List SourceOpening) (fits : SourceFramesFit state openings)
    (framed : NativeTranscriptFraming.Framed state.parent) (world : World) :
    OpeningKeyBudget state.parent.profile (verifySourceRegistry state parameters fuel openings) world
      (((min openings.length state.sources.val.length : ℕ) : ENNReal) * roleRate role) := by
  by_cases same : openings.length = (usedGroups state).length
  · have fitsCount : openings.length ≤ state.sources.val.length := same ▸ usedGroups_length_le state
    rw [Nat.min_eq_left fitsCount, same]
    exact sourceRegistry_openingKeyBudget state parameters role built fuel openings fits framed world
  · rw [verifySourceRegistry_wrong_count state parameters fuel openings same]
    exact OpeningKeyBudget.pure state.parent.profile none world _

/-- Excess packets are rejected before any batch can draw columns. -/
theorem sourceRegistry_batchIndexKeyBudget_min (state : State)
    (parameters : Fin state.sources.val.length → BatchParameters) (fuel : ℕ)
    (openings : List SourceOpening) (fits : SourceFramesFit state openings)
    (framed : NativeTranscriptFraming.Framed state.parent) (world : World) :
    KeyBudget (verifySourceRegistry state parameters fuel openings) world (min openings.length state.sources.val.length) := by
  by_cases enough : openings.length ≤ state.sources.val.length
  · rw [Nat.min_eq_left enough]
    exact sourceRegistry_batchIndexKeyBudget_packets state parameters fuel openings fits framed world
  · have groupCap := usedGroups_length_le state
    have wrong : openings.length ≠ (usedGroups state).length := fun equal => enough (equal ▸ groupCap)
    rw [verifySourceRegistry_wrong_count state parameters fuel openings wrong]
    exact KeyBudget.pure none world _

theorem sourceLoop_withoutKeySwitch (state : State) (parameters : Fin state.sources.val.length → BatchParameters)
    (fuel : ℕ) (groups : List (Fin (NativeSourceRegistry.groupCount state.sources)))
    (openings : List SourceOpening) (fits : SourceFramesFit state openings)
    (parent : Transcript) (world : World) (next : Transcript)
    (accepted : (run (verifySourceLoop state parameters fuel groups openings parent) world).run.1 = some next) :
    ExtendsWithoutKeySwitch parent next := by
  induction groups generalizing openings parent with
  | nil =>
    cases openings with
    | nil =>
      change some parent = some next at accepted
      rw [Option.some.inj accepted]
      exact ExtendsWithoutKeySwitch.refl _
    | cons => contradiction
  | cons group rest ih =>
    cases openings with
    | nil => contradiction
    | cons opening openings =>
      unfold verifySourceLoop at accepted
      split at accepted
      · rename_i query claim decodedQueries decodedClaims
        simp only [OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
        let params := parameters (NativeSourceRegistry.representative state.sources group)
        let first := verifyFromParametersTranscript params fuel query claim opening.responses parent
          (sourceRoot state group) opening.columns
        change (run ((run first world).run.1.elim (.pure none)
          (verifySourceLoop state parameters fuel rest openings)) world).run.1 = some next at accepted
        cases result : (run first world).run.1 with
        | none =>
          rw [result] at accepted
          contradiction
        | some current =>
          rw [result] at accepted
          obtain ⟨queryFits, responseFits⟩ := fits group query claim opening List.mem_cons_self decodedQueries decodedClaims
          have extended := verifyFromParametersTranscript_withoutKeySwitch params fuel query claim opening.responses
            parent (sourceRoot state group) opening.columns world current queryFits responseFits result
          exact extended.trans (ih openings (fun group query claim item member => fits group query claim item
            (List.mem_cons_of_mem _ member)) current accepted)
      · contradiction

theorem sourceLoop_extends (state : State) (parameters : Fin state.sources.val.length → BatchParameters)
    (fuel : ℕ) (groups : List (Fin (NativeSourceRegistry.groupCount state.sources)))
    (openings : List SourceOpening) (fits : SourceFramesFit state openings)
    (parent : Transcript) (world : World) (next : Transcript)
    (accepted : (run (verifySourceLoop state parameters fuel groups openings parent) world).run.1 = some next) :
    NativeTranscriptExtension.Extends parent next :=
  (sourceLoop_withoutKeySwitch state parameters fuel groups openings fits parent world next accepted).extends


/-- Every used group in a successful source loop has its actual native
batch call at the same ordinal, with the registry's query and claim rows. -/
theorem sourceLoop_call (state : State) (parameters : Fin state.sources.val.length → BatchParameters) (fuel : ℕ)
    (groups : List (Fin (NativeSourceRegistry.groupCount state.sources))) (openings : List SourceOpening)
    (fits : SourceFramesFit state openings) (parent : Transcript) (framed : NativeTranscriptFraming.Framed parent)
    (world : World) (next : Transcript)
    (accepted : (run (verifySourceLoop state parameters fuel groups openings parent) world).run.1 = some next)
    (ordinal : Fin groups.length) :
    let group := groups.get ordinal
    ∃ (opening : SourceOpening) (queries : BatchQueries) (claims : BatchClaims) (before after : Transcript),
      openings[ordinal.val]? = some opening ∧ sourceQueries state group = some queries ∧
      sourceClaims state group = some claims ∧ NativeTranscriptFraming.Framed before ∧ before.profile = parent.profile ∧
      let params := parameters (NativeSourceRegistry.representative state.sources group)
      (run (verifyFromParametersTranscript params fuel queries claims opening.responses before
        (sourceRoot state group) opening.columns) world).run.1 = some after ∧
      (run (verifyFromParameters params fuel queries claims opening.responses before
        (sourceRoot state group) opening.columns) world).run.1 = true ∧
      (run (verifyFromParameters params fuel queries claims opening.responses before
        (sourceRoot state group) opening.columns) world).run.2.Sublist
        (run (verifySourceLoop state parameters fuel groups openings parent) world).run.2 := by
  induction groups generalizing parent openings with
  | nil => exact Fin.elim0 ordinal
  | cons group rest ih =>
    cases openings with
    | nil => contradiction
    | cons opening openings =>
      cases queriesRead : sourceQueries state group with
      | none => simp [verifySourceLoop, queriesRead, run] at accepted
      | some queries =>
        cases claimsRead : sourceClaims state group with
        | none => simp [verifySourceLoop, queriesRead, claimsRead, run] at accepted
        | some claims =>
          let params := parameters (NativeSourceRegistry.representative state.sources group)
          let first := verifyFromParametersTranscript params fuel queries claims opening.responses parent
            (sourceRoot state group) opening.columns
          simp only [verifySourceLoop, queriesRead, claimsRead, OracleProgram.run_bind, ObservationReplay.run_bind] at accepted ⊢
          change (run ((run first world).run.1.elim (.pure none)
            (verifySourceLoop state parameters fuel rest openings)) world).run.1 = some next at accepted
          cases returned : (run first world).run.1 with
          | none => rw [returned] at accepted; contradiction
          | some current =>
            rw [returned, Option.elim_some] at accepted
            refine Fin.cases ?_ (fun index => ?_) ordinal
            · have original := verifyFromParametersTranscript_run params fuel queries claims opening.responses
                parent (sourceRoot state group) opening.columns world
              change (run (verifyFromParameters params fuel queries claims opening.responses parent
                (sourceRoot state group) opening.columns) world).run =
                ((run first world).run.1.isSome, (run first world).run.2) at original
              have checked : (run (verifyFromParameters params fuel queries claims opening.responses parent
                (sourceRoot state group) opening.columns) world).run.1 = true := by
                rw [original, returned]
                rfl
              have logged : (run (verifyFromParameters params fuel queries claims opening.responses parent
                  (sourceRoot state group) opening.columns) world).run.2.Sublist
                  ((run first world).run.2 ++ (run (verifySourceLoop state parameters fuel rest openings current) world).run.2) := by
                rw [original]
                exact List.sublist_append_left _ _
              exact ⟨opening, queries, claims, parent, current, rfl, queriesRead, claimsRead, framed, rfl, returned, checked, logged⟩
            · obtain ⟨queryFit, responseFit⟩ := fits group queries claims opening List.mem_cons_self queriesRead claimsRead
              have extended := verifyFromParametersTranscript_extends params fuel queries claims opening.responses
                parent (sourceRoot state group) opening.columns world current queryFit responseFit returned
              have tailFits : SourceFramesFit state openings :=
                fun group queries claims item member => fits group queries claims item (List.mem_cons_of_mem _ member)
              obtain ⟨item, decodedQueries, decodedClaims, before, after, atOpening, gotQueries, gotClaims,
                beforeFramed, profileEq, checkedTranscript, checked, logged⟩ :=
                ih openings tailFits current (NativeTranscriptFraming.of_extension framed extended) accepted index
              obtain ⟨_, _, _, currentProfile⟩ := extended
              exact ⟨item, decodedQueries, decodedClaims, before, after, atOpening, gotQueries, gotClaims,
                beforeFramed, profileEq.trans currentProfile, checkedTranscript, checked, logged.trans (List.sublist_append_right _ _)⟩

/-- On success the registry returns the transcript after the last used
representative and preserves the original profile and valid frames. -/
theorem sourceRegistry_withoutKeySwitch (state : State) (parameters : Fin state.sources.val.length → BatchParameters)
    (fuel : ℕ) (openings : List SourceOpening) (fits : SourceFramesFit state openings)
    (world : World) (next : Transcript)
    (accepted : (run (verifySourceRegistry state parameters fuel openings) world).run.1 = some next) :
    ExtendsWithoutKeySwitch state.parent next := by
  cases sealed : (sealBatch state openings.length).2 with
  | error reason =>
    simp only [verifySourceRegistry, sealed] at accepted
    contradiction
  | ok value =>
    cases value
    simp only [verifySourceRegistry, sealed] at accepted
    exact (seal_withoutKeySwitch state openings.length sealed).trans
      (sourceLoop_withoutKeySwitch state parameters fuel (usedGroups state) openings fits
        (sealBatch state openings.length).1.parent world next accepted)

theorem sourceRegistry_extends (state : State) (parameters : Fin state.sources.val.length → BatchParameters)
    (fuel : ℕ) (openings : List SourceOpening) (fits : SourceFramesFit state openings)
    (world : World) (next : Transcript)
    (accepted : (run (verifySourceRegistry state parameters fuel openings) world).run.1 = some next) :
    NativeTranscriptExtension.Extends state.parent next :=
  (sourceRegistry_withoutKeySwitch state parameters fuel openings fits world next accepted).extends


/-- The seal and source grouping determine which accepted call discharges
each used representative. The proof contributes only responses and columns. -/
theorem sourceRegistry_call (state : State) (parameters : Fin state.sources.val.length → BatchParameters)
    (fuel : ℕ) (openings : List SourceOpening) (fits : SourceFramesFit state openings)
    (framed : NativeTranscriptFraming.Framed state.parent) (world : World) (next : Transcript)
    (accepted : (run (verifySourceRegistry state parameters fuel openings) world).run.1 = some next)
    (ordinal : Fin (usedGroups state).length) :
    let group := (usedGroups state).get ordinal
    ∃ (opening : SourceOpening) (queries : BatchQueries) (claims : BatchClaims) (before : Transcript),
      openings[ordinal.val]? = some opening ∧ sourceQueries state group = some queries ∧
      sourceClaims state group = some claims ∧ NativeTranscriptFraming.Framed before ∧ before.profile = state.parent.profile ∧
      let params := parameters (NativeSourceRegistry.representative state.sources group)
      (run (verifyFromParameters params fuel queries claims opening.responses before
        (sourceRoot state group) opening.columns) world).run.1 = true ∧
      (run (verifyFromParameters params fuel queries claims opening.responses before
        (sourceRoot state group) opening.columns) world).run.2.Sublist
        (run (verifySourceRegistry state parameters fuel openings) world).run.2 := by
  cases sealed : (sealBatch state openings.length).2 with
  | error reason =>
    simp only [verifySourceRegistry, sealed] at accepted
    contradiction
  | ok value =>
    cases value
    simp only [verifySourceRegistry, sealed] at accepted ⊢
    have extended := seal_extends state openings.length sealed
    have afterSeal := NativeTranscriptFraming.of_extension framed extended
    obtain ⟨opening, queries, claims, before, _, atOpening, gotQueries, gotClaims, beforeFramed, profileEq, _, checked, logged⟩ :=
      sourceLoop_call state parameters fuel (usedGroups state) openings fits (sealBatch state openings.length).1.parent
        afterSeal world next accepted ordinal
    obtain ⟨_, _, _, sealProfile⟩ := extended
    exact ⟨opening, queries, claims, before, atOpening, gotQueries, gotClaims, beforeFramed, profileEq.trans sealProfile, checked, logged⟩

/-- A source obligation selected by the lookup verifier, before sealing
the deferred registry. Its raw query and claim use the BabyBear codecs. -/
structure SourceClaim where
  slot : Usize
  query : NativeBabyBearColumnChecks.RawQuery
  values : NativeBabyBearColumnAuthentication.Row

def sourceClaimPayload (state : State) (claim : SourceClaim) : Input :=
  NativeDeferredOpeningBatch.claimPayload ⟨state.claims.val.length, state.claims.property⟩ claim.slot
    (NativeBabyBearBatchRoot.wireQuery claim.query) (NativeBabyBearBatchRoot.wireRow claim.values)

theorem sourceClaimPayload_wire (state : State) (claim : SourceClaim) :
    sourceClaimPayload state claim =
      NativeUsizeMessage.encode ⟨state.claims.val.length, state.claims.property⟩ ++
      NativeUsizeMessage.encode claim.slot ++
      (NativePrefixCodec.vector (NativePrefixCodec.product NativeBabyBearColumnChecks.rawMatrixCodec
        NativeBabyBearColumnChecks.rawMatrixCodec)).encode claim.query ++
      NativeBabyBearColumnAuthentication.rowCodec.encode claim.values := by
  unfold sourceClaimPayload NativeDeferredOpeningBatch.claimPayload
  rw [NativeBabyBearBatchRoot.wireQuery_encode, NativeBabyBearBatchRoot.wireRow_encode]

/-- Bind the next source obligation to the current parent. Validation is
against the parameters in its original source slot. -/
def bindSourceClaim (parameters : ℕ → BatchParameters) (state : State) (claim : SourceClaim) : Option State :=
  if slotFits : claim.slot.val < state.sources.val.length then
    let params := parameters claim.slot.val
    if claim.query.val.length = params.numVariables.val ∧ claim.values.val.length = params.width.val ∧
        (claim.query.val.mapM (NativeBabyBearColumnChecks.interpretPair params.width.val)).isSome = true then
      if countFits : state.claims.val.length + 1 < 2 ^ 64 then
        let entry : NativeDeferredOpeningBatch.Claim state.sources :=
          ⟨⟨claim.slot.val, slotFits⟩, NativeBabyBearBatchRoot.wireQuery claim.query,
            NativeBabyBearBatchRoot.wireRow claim.values⟩
        some ⟨state.sources, NativeTranscript.appendBytes state.parent NativeDeferredOpeningBatch.claimLabel
            (sourceClaimPayload state claim),
          ⟨state.claims.val ++ [entry], by simpa only [List.length_append, List.length_singleton] using countFits⟩⟩
      else none
    else none
  else none

def bindSourceClaims (parameters : ℕ → BatchParameters) : List SourceClaim → State → Option State
  | [], state => some state
  | claim :: rest, state =>
    (bindSourceClaim parameters state claim).bind (bindSourceClaims parameters rest)

theorem bindSourceClaim_withoutKeySwitch (parameters : ℕ → BatchParameters) (state : State) (claim : SourceClaim)
    (next : State) (fits : (sourceClaimPayload state claim).length < TranscriptFrame.lengthLimit)
    (bound : bindSourceClaim parameters state claim = some next) :
    NativeRootExtensionMentions.ExtendsWithoutKeySwitch state.parent next.parent := by
  unfold bindSourceClaim at bound
  split at bound
  · dsimp only at bound
    split at bound
    · split at bound
      · cases Option.some.inj bound
        exact NativeRootExtensionMentions.ExtendsWithoutKeySwitch.absorb state.parent
          ⟨1, NativeDeferredOpeningBatch.claimLabel, sourceClaimPayload state claim⟩
          ⟨by change (utf8 "packed deferred opening claim v1").length < _; decide +kernel, fits⟩
          (fun same => (by decide +kernel :
            NativeDeferredOpeningBatch.claimLabel ≠ NativeBabyBearKeySwitchBinding.label) same.2)
      · contradiction
    · contradiction
  · contradiction

theorem bindSourceClaim_extends (parameters : ℕ → BatchParameters) (state : State) (claim : SourceClaim)
    (next : State) (fits : (sourceClaimPayload state claim).length < TranscriptFrame.lengthLimit)
    (bound : bindSourceClaim parameters state claim = some next) :
    NativeTranscriptExtension.Extends state.parent next.parent :=
  (bindSourceClaim_withoutKeySwitch parameters state claim next fits bound).extends

/-- Frame-size premises apply at each actual binding, with the exact
insertion counter included in the payload. -/
def ClaimFramesFit (claims : List SourceClaim) : Prop :=
  ∀ state claim, claim ∈ claims → (sourceClaimPayload state claim).length < TranscriptFrame.lengthLimit

theorem bindSourceClaims_extends (parameters : ℕ → BatchParameters) (claims : List SourceClaim)
    (state next : State) (fits : ClaimFramesFit claims) (bound : bindSourceClaims parameters claims state = some next) :
    NativeTranscriptExtension.Extends state.parent next.parent := by
  induction claims generalizing state with
  | nil =>
    change some state = some next at bound
    rw [Option.some.inj bound]
    exact NativeTranscriptExtension.Extends.refl _
  | cons claim rest ih =>
    obtain ⟨current, first, later⟩ := Option.bind_eq_some_iff.mp bound
    exact (bindSourceClaim_extends parameters state claim current (fits state claim List.mem_cons_self) first).trans
      (ih current (fun prior entry member => fits prior entry (List.mem_cons_of_mem _ member)) later)

def verifyBoundSources (state : State) (parameters : ℕ → BatchParameters) (fuel : ℕ)
    (claims : List SourceClaim) (openings : List SourceOpening) : Program (Option Transcript) :=
  match bindSourceClaims parameters claims state with
  | none => .pure none
  | some bound => verifySourceRegistry bound (fun slot => parameters slot.val) fuel openings

theorem boundSources_columnKeyBudget (state : State) (parameters : ℕ → BatchParameters) (fuel : ℕ)
    (claims : List SourceClaim) (openings : List SourceOpening) (fits : ClaimFramesFit claims)
    (batchFits : ∀ bound, bindSourceClaims parameters claims state = some bound → SourceFramesFit bound openings)
    (framed : NativeTranscriptFraming.Framed state.parent) (world : World) :
    ColumnKeyBudget (verifyBoundSources state parameters fuel claims openings) world 0 := by
  unfold verifyBoundSources
  split
  · exact ColumnKeyBudget.pure none world 0
  next bound checked =>
    have extended := bindSourceClaims_extends parameters claims state bound fits checked
    exact sourceRegistry_columnKeyBudget bound (fun slot => parameters slot.val) fuel openings
      (batchFits bound checked) (NativeTranscriptFraming.of_extension framed extended) world

/-- The shared-helper call feeds its successful parent to claim binding,
then the registry checks the packet count, seals, and verifies all used sources. -/
def verifyHelpersAndSources (helper : BatchParameters) (helperFuel : ℕ)
    (query : NativeBabyBearColumnChecks.RawQuery) (repetitions : List ℕ) (roots : List Digest)
    (claims : List NativeBabyBearColumnAuthentication.Row)
    (helpers : List (NativeBabyBearSingleOpening.Responses × List Column))
    (state : State) (parameters : ℕ → BatchParameters) (sourceFuel : ℕ)
    (sourceObligations : List SourceClaim) (openings : List SourceOpening) : Program (Option Transcript) :=
  bind (NativeBabyBearSingleOpening.verifySharedHelpers helper helperFuel query repetitions roots claims helpers state.parent)
    (fun result => result.elim (.pure none) fun parent =>
      verifyBoundSources { state with parent := parent } parameters sourceFuel sourceObligations openings)

theorem helpersAndSources_columnKeyBudget (helper : BatchParameters) (helperFuel : ℕ)
    (query : NativeBabyBearColumnChecks.RawQuery) (repetitions : List ℕ) (roots : List Digest)
    (claims : List NativeBabyBearColumnAuthentication.Row)
    (helpers : List (NativeBabyBearSingleOpening.Responses × List Column))
    (helperFits : ∀ items, NativeBabyBearSingleOpening.checkedHelperItems repetitions roots claims helpers = some items →
      ∀ item ∈ items, (NativeBabyBearSingleOpening.queryBytes item.root query item.claim).length <
        TranscriptFrame.lengthLimit ∧
        (NativeBabyBearSingleOpening.responsesCodec.encode item.responses).length < TranscriptFrame.lengthLimit)
    (state : State) (parameters : ℕ → BatchParameters) (sourceFuel : ℕ)
    (sourceObligations : List SourceClaim) (openings : List SourceOpening)
    (sourceFits : ClaimFramesFit sourceObligations)
    (batchFits : ∀ parent bound, bindSourceClaims parameters sourceObligations { state with parent := parent } = some bound →
      SourceFramesFit bound openings)
    (framed : NativeTranscriptFraming.Framed state.parent) (world : World) :
    ColumnKeyBudget (verifyHelpersAndSources helper helperFuel query repetitions roots claims helpers state parameters
      sourceFuel sourceObligations openings) world repetitions.sum := by
  exact NativeBabyBearSingleIndexCut.ColumnKeyBudget.afterSharedHelpers helper helperFuel query repetitions roots
    claims helpers helperFits state.parent framed world
    (fun parent => verifyBoundSources { state with parent := parent } parameters sourceFuel sourceObligations openings) 0
    (fun parent nextFramed => boundSources_columnKeyBudget { state with parent := parent } parameters sourceFuel
      sourceObligations openings sourceFits (batchFits parent) nextFramed world)

open NativeLookupRequestWire (Request)
open NativePrefixCodec (Vector)
open NativeBabyBearColumnAuthentication (Row)
open NativeBabyBearColumnChecks (RawQuery)

structure SourceProgress where
  state : State
  representatives : List (NativeCanonicalLookupWire.Source × Row)

def afterSourceContext (parameters : ℕ → BatchParameters) (query : RawQuery)
    (values : Vector Row) (slot : Usize) (before : SourceProgress) (context : Digest) : Option SourceProgress := do
  let source ← before.state.sources.val[slot.val]?
  let row ← values.val[slot.val]?
  let key : NativeCanonicalLookupWire.Source := (context, source.2)
  match before.representatives.find? (fun entry => decide (entry.1 = key)) with
  | some entry => if entry.2.val = row.val then some before else none
  | none =>
    let state ← bindSourceClaim parameters before.state ⟨slot, query, row⟩
    some ⟨state, before.representatives ++ [(key, row)]⟩

/-- Used slots hash their parameter context before comparing aliases.
An equal alias contributes no duplicate claim. -/
def sourceStep {count : ℕ} (parameters : ℕ → BatchParameters) (requests : Vector Request)
    (query : RawQuery) (values : Vector Row) (slot : Fin count) (fits : count < 2 ^ 64)
    (before : SourceProgress) : Program (Option SourceProgress) :=
  if NativeSharedSourceClaims.used requests slot then
    .hash (contextInput (parameters slot.val)) fun context =>
      .pure (afterSourceContext parameters query values ⟨slot.val, slot.isLt.trans fits⟩ before context)
  else .pure (some before)

theorem afterSourceContext_alias (parameters : ℕ → BatchParameters) (query : RawQuery)
    (values : Vector Row) (slot : Usize) (before : SourceProgress) (context : Digest)
    (source : NativeCanonicalLookupWire.Source) (row : Row) (previous : NativeCanonicalLookupWire.Source × Row)
    (sourceAt : before.state.sources.val[slot.val]? = some source) (rowAt : values.val[slot.val]? = some row)
    (aliasAt : before.representatives.find? (fun entry => decide (entry.1 = (context, source.2))) = some previous) :
    afterSourceContext parameters query values slot before context =
      if previous.2.val = row.val then some before else none := by
  simp only [afterSourceContext, sourceAt, rowAt, Option.bind_eq_bind, Option.bind_some, aliasAt]

theorem sourceStep_unused {count : ℕ} (parameters : ℕ → BatchParameters) (requests : Vector Request)
    (query : RawQuery) (values : Vector Row) (slot : Fin count) (fits : count < 2 ^ 64)
    (before : SourceProgress) (world : World) (unused : NativeSharedSourceClaims.used requests slot ≠ true) :
    (run (sourceStep parameters requests query values slot fits before) world).run = (some before, []) := by
  rw [sourceStep, ite_eq_right unused]
  rfl

def sourceClaimLoop {count : ℕ} (parameters : ℕ → BatchParameters) (requests : Vector Request)
    (query : RawQuery) (values : Vector Row) (fits : count < 2 ^ 64) :
    List (Fin count) → SourceProgress → Program (Option SourceProgress)
  | [], before => .pure (some before)
  | slot :: rest, before =>
    bind (sourceStep parameters requests query values slot fits before)
      (fun result => result.elim (.pure none) (sourceClaimLoop parameters requests query values fits rest))

def collectSourceClaims (state : State) (parameters : ℕ → BatchParameters) (requests : Vector Request)
    (query : RawQuery) (values : Vector Row) : Program (Option SourceProgress) :=
  if values.val.length = state.sources.val.length then
    sourceClaimLoop parameters requests query values state.sources.property (List.finRange state.sources.val.length)
      ⟨state, []⟩
  else .pure none

private theorem afterSourceContext_sources (parameters : ℕ → BatchParameters) (query : RawQuery)
    (values : Vector Row) (slot : Usize) (before after : SourceProgress) (context : Digest)
    (accepted : afterSourceContext parameters query values slot before context = some after) :
    after.state.sources = before.state.sources := by
  obtain ⟨_, _, accepted⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨_, _, accepted⟩ := Option.bind_eq_some_iff.mp accepted
  dsimp only at accepted
  split at accepted
  · split at accepted
    · cases Option.some.inj accepted
      rfl
    · contradiction
  · obtain ⟨bound, pushed, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    cases Option.some.inj accepted
    unfold bindSourceClaim at pushed
    split at pushed
    · dsimp only at pushed
      split at pushed
      · split at pushed
        · cases Option.some.inj pushed
          rfl
        · contradiction
      · contradiction
    · contradiction

private theorem sourceStep_sources {count : ℕ} (parameters : ℕ → BatchParameters) (requests : Vector Request)
    (query : RawQuery) (values : Vector Row) (slot : Fin count) (fits : count < 2 ^ 64)
    (before after : SourceProgress) (world : World)
    (accepted : (run (sourceStep parameters requests query values slot fits before) world).run.1 = some after) :
    after.state.sources = before.state.sources := by
  unfold sourceStep at accepted
  split at accepted
  · simp only [run, ObservationReplay.hash, ObservationReplay.run_bind, WriterT.run_mk,
      CanonicalTranscriptSampler.run_pure] at accepted
    exact afterSourceContext_sources parameters query values _ before after _ accepted
  · change some before = some after at accepted
    cases Option.some.inj accepted
    rfl

theorem collectSourceClaims_sources (state : State) (parameters : ℕ → BatchParameters)
    (requests : Vector Request) (query : RawQuery) (values : Vector Row) (after : SourceProgress) (world : World)
    (accepted : (run (collectSourceClaims state parameters requests query values) world).run.1 = some after) :
    after.state.sources = state.sources := by
  have loop {count : ℕ} (fits : count < 2 ^ 64) (slots : List (Fin count)) (before : SourceProgress)
      (accepted : (run (sourceClaimLoop parameters requests query values fits slots before) world).run.1 = some after) :
      after.state.sources = before.state.sources := by
    induction slots generalizing before with
    | nil =>
      change some before = some after at accepted
      cases Option.some.inj accepted
      rfl
    | cons slot rest ih =>
      simp only [sourceClaimLoop, OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
      cases first : (run (sourceStep parameters requests query values slot fits before) world).run.1 with
      | none => rw [first] at accepted; contradiction
      | some current =>
        rw [first] at accepted
        exact (ih current accepted).trans (sourceStep_sources parameters requests query values slot fits before current world first)
  unfold collectSourceClaims at accepted
  split at accepted
  · exact loop state.sources.property _ ⟨state, []⟩ accepted
  · contradiction

/-- The retained obligation uses the complete context and root key and
the original lookup query and row. -/
def RetainedSource (query : RawQuery) (progress : SourceProgress) (key : NativeCanonicalLookupWire.Source)
    (row : Row) : Prop :=
  ∃ entry : NativeDeferredOpeningBatch.Claim progress.state.sources,
    entry ∈ progress.state.claims.val ∧ progress.state.sources.val.get entry.slot = key ∧
      entry.query = wireQuery query ∧ entry.values = wireRow row

private theorem bindSourceClaim_retained (parameters : ℕ → BatchParameters)
    (query : RawQuery) (slot : Usize) (row : Row) (before after : SourceProgress)
    (bound : bindSourceClaim parameters before.state ⟨slot, query, row⟩ = some after.state)
    (key : NativeCanonicalLookupWire.Source) (located : before.state.sources.val[slot.val]? = some key) :
    RetainedSource query after key row := by
  unfold bindSourceClaim at bound
  split at bound
  · rename_i inside
    dsimp only at bound
    split at bound
    · split at bound
      · have equal := Option.some.inj bound
        rcases after with ⟨target, representatives⟩
        dsimp only at equal
        subst target
        refine ⟨⟨⟨slot.val, inside⟩, wireQuery query, wireRow row⟩, List.mem_append_right _ (by simp), ?_, rfl, rfl⟩
        exact (List.getElem?_eq_some_iff.mp located).2
      · contradiction
    · contradiction
  · contradiction

private theorem bindSourceClaim_preserves (parameters : ℕ → BatchParameters)
    (query : RawQuery) (slot : Usize) (row : Row) (before after : SourceProgress)
    (bound : bindSourceClaim parameters before.state ⟨slot, query, row⟩ = some after.state)
    (key : NativeCanonicalLookupWire.Source) (value : Row) (retained : RetainedSource query before key value) :
    RetainedSource query after key value := by
  unfold bindSourceClaim at bound
  split at bound
  · dsimp only at bound
    split at bound
    · split at bound
      · have equal := Option.some.inj bound
        rcases after with ⟨target, representatives⟩
        dsimp only at equal
        subst target
        obtain ⟨entry, member, sourceEq, queryEq, rowEq⟩ := retained
        exact ⟨entry, List.mem_append_left _ member, sourceEq, queryEq, rowEq⟩
      · contradiction
    · contradiction
  · contradiction

private theorem afterSourceContext_cover (parameters : ℕ → BatchParameters) (query : RawQuery)
    (values : Vector Row) (slot : Usize) (before after : SourceProgress) (context : Digest)
    (known : ∀ key row, (key, row) ∈ before.representatives → RetainedSource query before key row)
    (coherent : ∀ source, before.state.sources.val[slot.val]? = some source → source.1 = context)
    (accepted : afterSourceContext parameters query values slot before context = some after) :
    (∀ key row, RetainedSource query before key row → RetainedSource query after key row) ∧
    (∀ key row, (key, row) ∈ after.representatives → RetainedSource query after key row) ∧
    ∃ key row, before.state.sources.val[slot.val]? = some key ∧ values.val[slot.val]? = some row ∧
      RetainedSource query after key row := by
  obtain ⟨source, located, accepted⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨row, read, accepted⟩ := Option.bind_eq_some_iff.mp accepted
  dsimp only at accepted
  have contextEq := coherent source located
  have sourceEq : (context, source.2) = source := Prod.ext contextEq.symm rfl
  split at accepted
  · rename_i previous matchedAlias
    split at accepted
    · rename_i same
      cases Option.some.inj accepted
      have witness := List.find?_eq_some_iff_getElem.mp matchedAlias
      obtain ⟨index, inside, found, _⟩ := witness.2
      have member : previous ∈ before.representatives := found ▸ List.getElem_mem inside
      have old := known previous.1 previous.2 (by cases previous; exact member)
      have keyEq : previous.1 = source := (of_decide_eq_true witness.1).trans sourceEq
      have rowEq : previous.2 = row := Subtype.ext same
      rw [keyEq, rowEq] at old
      exact ⟨fun _ _ h => h, known, source, row, located, read, old⟩
    · contradiction
  · obtain ⟨target, bound, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    cases Option.some.inj accepted
    constructor
    · intro key value retained
      exact bindSourceClaim_preserves parameters query slot row before _ bound key value retained
    · have retained := bindSourceClaim_retained parameters query slot row before
        ⟨target, before.representatives ++ [((context, source.2), row)]⟩ bound source located
      refine ⟨?_, source, row, located, read, retained⟩
      intro key value member
      rcases List.mem_append.mp member with old | fresh
      · exact bindSourceClaim_preserves parameters query slot row before _ bound key value (known key value old)
      · obtain ⟨keyEq, rowEq⟩ := Prod.mk.inj (List.mem_singleton.mp fresh)
        rwa [← sourceEq, ← keyEq, ← rowEq] at retained

/-- A used slot is assigned to its full canonical registry key. -/
def SourceContextCoherent (parameters : ℕ → BatchParameters) (world : World) (state : State) : Prop :=
  ∀ slot : ℕ, ∀ source, state.sources.val[slot]? = some source →
    source.1 = InputIndexedOracle.sha512 world (contextInput (parameters slot))

private theorem sourceStep_cover {count : ℕ} (parameters : ℕ → BatchParameters) (requests : Vector Request)
    (query : RawQuery) (values : Vector Row) (slot : Fin count) (fits : count < 2 ^ 64)
    (before after : SourceProgress) (world : World)
    (known : ∀ key row, (key, row) ∈ before.representatives → RetainedSource query before key row)
    (coherent : SourceContextCoherent parameters world before.state)
    (accepted : (run (sourceStep parameters requests query values slot fits before) world).run.1 = some after) :
    (∀ key row, RetainedSource query before key row → RetainedSource query after key row) ∧
    (∀ key row, (key, row) ∈ after.representatives → RetainedSource query after key row) ∧
    (NativeSharedSourceClaims.used requests slot = true →
      ∃ key row, before.state.sources.val[slot.val]? = some key ∧ values.val[slot.val]? = some row ∧
        RetainedSource query after key row) := by
  unfold sourceStep at accepted
  split at accepted
  · simp only [run, ObservationReplay.hash, ObservationReplay.run_bind, WriterT.run_mk,
      CanonicalTranscriptSampler.run_pure] at accepted
    obtain ⟨retained, representatives, current⟩ := afterSourceContext_cover parameters query values
      ⟨slot.val, slot.isLt.trans fits⟩ before after _ known (coherent slot.val) accepted
    exact ⟨retained, representatives, fun _ => current⟩
  · rename_i unused
    change some before = some after at accepted
    cases Option.some.inj accepted
    exact ⟨fun _ _ h => h, known, fun used => False.elim (unused used)⟩

private theorem sourceClaimLoop_cover {count : ℕ} (parameters : ℕ → BatchParameters) (requests : Vector Request)
    (query : RawQuery) (values : Vector Row) (fits : count < 2 ^ 64)
    (slots : List (Fin count)) (before after : SourceProgress) (world : World)
    (known : ∀ key row, (key, row) ∈ before.representatives → RetainedSource query before key row)
    (coherent : SourceContextCoherent parameters world before.state)
    (accepted : (run (sourceClaimLoop parameters requests query values fits slots before) world).run.1 = some after) :
    (∀ key row, RetainedSource query before key row → RetainedSource query after key row) ∧
    ∀ slot ∈ slots, NativeSharedSourceClaims.used requests slot = true →
      ∃ key row, before.state.sources.val[slot.val]? = some key ∧ values.val[slot.val]? = some row ∧
        RetainedSource query after key row := by
  induction slots generalizing before with
  | nil =>
    change some before = some after at accepted
    cases Option.some.inj accepted
    exact ⟨fun _ _ h => h, fun _ member => False.elim (List.not_mem_nil member)⟩
  | cons first rest ih =>
    simp only [sourceClaimLoop, OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
    cases step : (run (sourceStep parameters requests query values first fits before) world).run.1 with
    | none => rw [step] at accepted; contradiction
    | some current =>
      rw [step, Option.elim_some] at accepted
      obtain ⟨retained, knownNext, head⟩ := sourceStep_cover parameters requests query values first fits before
        current world known coherent step
      have sources := sourceStep_sources parameters requests query values first fits before current world step
      have coherentNext : SourceContextCoherent parameters world current.state := by
        unfold SourceContextCoherent at coherent ⊢
        rwa [sources]
      obtain ⟨later, tail⟩ := ih current knownNext coherentNext accepted
      refine ⟨fun key row old => later key row (retained key row old), ?_⟩
      intro slot member used
      rcases List.mem_cons.mp member with same | present
      · subst slot
        obtain ⟨key, row, located, value, currentEntry⟩ := head used
        exact ⟨key, row, located, value, later key row currentEntry⟩
      · obtain ⟨key, row, located, value, lastEntry⟩ := tail slot present used
        rw [sources] at located
        exact ⟨key, row, located, value, lastEntry⟩

/-- Both original used slots and equal-value aliases have a concrete claim
entry in the actual collected state. -/
theorem collectSourceClaims_covers (state : State) (parameters : ℕ → BatchParameters)
    (requests : Vector Request) (query : RawQuery) (values : Vector Row) (after : SourceProgress) (world : World)
    (coherent : SourceContextCoherent parameters world state)
    (accepted : (run (collectSourceClaims state parameters requests query values) world).run.1 = some after)
    (slot : Fin state.sources.val.length) (used : NativeSharedSourceClaims.used requests slot = true) :
    ∃ key row, state.sources.val[slot.val]? = some key ∧ values.val[slot.val]? = some row ∧
      RetainedSource query after key row := by
  unfold collectSourceClaims at accepted
  split at accepted
  · exact (sourceClaimLoop_cover parameters requests query values state.sources.property _ ⟨state, []⟩ after
      world (fun _ _ member => False.elim (List.not_mem_nil member)) coherent accepted).2 slot
      (List.mem_finRange slot) used
  · contradiction

private theorem sourceStep_noOutput {count : ℕ} (parameters : ℕ → BatchParameters) (requests : Vector Request)
    (query : RawQuery) (values : Vector Row) (slot : Fin count) (fits : count < 2 ^ 64)
    (before : SourceProgress) (world : World) (input : Input) (offset : ℕ) (bytes : Input) :
    NativeTranscript.Observation.output input offset bytes ∉
      (run (sourceStep parameters requests query values slot fits before) world).run.2 := by
  unfold sourceStep
  split
  · simp only [run, ObservationReplay.hash, ObservationReplay.run_bind, WriterT.run_mk,
      CanonicalTranscriptSampler.run_pure, List.append_nil, List.mem_singleton, reduceCtorEq, not_false_eq_true]
  · exact List.not_mem_nil

private theorem sourceClaimLoop_noOutput {count : ℕ} (parameters : ℕ → BatchParameters)
    (requests : Vector Request) (query : RawQuery) (values : Vector Row) (fits : count < 2 ^ 64)
    (slots : List (Fin count)) (before : SourceProgress) (world : World)
    (input : Input) (offset : ℕ) (bytes : Input) :
    NativeTranscript.Observation.output input offset bytes ∉
      (run (sourceClaimLoop parameters requests query values fits slots before) world).run.2 := by
  induction slots generalizing before with
  | nil => exact List.not_mem_nil
  | cons slot rest ih =>
    unfold sourceClaimLoop
    rw [OracleProgram.run_bind, ObservationReplay.run_bind, List.mem_append]
    apply not_or.mpr
    refine ⟨sourceStep_noOutput parameters requests query values slot fits before world input offset bytes, ?_⟩
    cases (run (sourceStep parameters requests query values slot fits before) world).run.1 with
    | none => exact List.not_mem_nil
    | some after => exact ih after

theorem collectSourceClaims_noOutput (state : State) (parameters : ℕ → BatchParameters)
    (requests : Vector Request) (query : RawQuery) (values : Vector Row) (world : World)
    (input : Input) (offset : ℕ) (bytes : Input) :
    NativeTranscript.Observation.output input offset bytes ∉
      (run (collectSourceClaims state parameters requests query values) world).run.2 := by
  unfold collectSourceClaims
  split
  · exact sourceClaimLoop_noOutput parameters requests query values state.sources.property _ _ world input offset bytes
  · exact List.not_mem_nil

theorem collectSourceClaims_columnKeyBudget (state : State) (parameters : ℕ → BatchParameters)
    (requests : Vector Request) (query : RawQuery) (values : Vector Row) (world : World) :
    ColumnKeyBudget (collectSourceClaims state parameters requests query values) world 0 := by
  refine ⟨∅, by simp, ?_⟩
  intro input _ offset bytes _ _ observed
  exact False.elim (collectSourceClaims_noOutput state parameters requests query values world input offset bytes observed)

def LookupClaimFramesFit (query : RawQuery) (values : Vector Row) : Prop :=
  ∀ state slot row, row ∈ values.val →
    (sourceClaimPayload state ⟨slot, query, row⟩).length < TranscriptFrame.lengthLimit

private theorem afterSourceContext_withoutKeySwitch (parameters : ℕ → BatchParameters) (query : RawQuery) (values : Vector Row)
    (slot : Usize) (before after : SourceProgress) (context : Digest)
    (fits : LookupClaimFramesFit query values)
    (accepted : afterSourceContext parameters query values slot before context = some after) :
    NativeRootExtensionMentions.ExtendsWithoutKeySwitch before.state.parent after.state.parent := by
  obtain ⟨source, found, accepted⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨row, read, accepted⟩ := Option.bind_eq_some_iff.mp accepted
  dsimp only at accepted
  split at accepted
  · split at accepted
    · cases Option.some.inj accepted
      exact NativeRootExtensionMentions.ExtendsWithoutKeySwitch.refl _
    · contradiction
  · obtain ⟨bound, pushed, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    cases Option.some.inj accepted
    exact bindSourceClaim_withoutKeySwitch parameters before.state ⟨slot, query, row⟩ bound
      (fits before.state slot row (List.mem_of_getElem? read)) pushed

private theorem sourceStep_withoutKeySwitch {count : ℕ} (parameters : ℕ → BatchParameters) (requests : Vector Request)
    (query : RawQuery) (values : Vector Row) (slot : Fin count) (fits : count < 2 ^ 64)
    (before after : SourceProgress) (world : World) (frameFits : LookupClaimFramesFit query values)
    (accepted : (run (sourceStep parameters requests query values slot fits before) world).run.1 = some after) :
    NativeRootExtensionMentions.ExtendsWithoutKeySwitch before.state.parent after.state.parent := by
  unfold sourceStep at accepted
  split at accepted
  · simp only [run, ObservationReplay.hash, ObservationReplay.run_bind, WriterT.run_mk,
      CanonicalTranscriptSampler.run_pure] at accepted
    exact afterSourceContext_withoutKeySwitch parameters query values _ before after _ frameFits accepted
  · change some before = some after at accepted
    cases Option.some.inj accepted
    exact NativeRootExtensionMentions.ExtendsWithoutKeySwitch.refl _

private theorem sourceClaimLoop_withoutKeySwitch {count : ℕ} (parameters : ℕ → BatchParameters) (requests : Vector Request)
    (query : RawQuery) (values : Vector Row) (fits : count < 2 ^ 64)
    (slots : List (Fin count)) (before after : SourceProgress) (world : World)
    (frameFits : LookupClaimFramesFit query values)
    (accepted : (run (sourceClaimLoop parameters requests query values fits slots before) world).run.1 = some after) :
    NativeRootExtensionMentions.ExtendsWithoutKeySwitch before.state.parent after.state.parent := by
  induction slots generalizing before with
  | nil =>
    change some before = some after at accepted
    cases Option.some.inj accepted
    exact NativeRootExtensionMentions.ExtendsWithoutKeySwitch.refl _
  | cons slot rest ih =>
    simp only [sourceClaimLoop, OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
    cases first : (run (sourceStep parameters requests query values slot fits before) world).run.1 with
    | none =>
      rw [first] at accepted
      contradiction
    | some current =>
      rw [first] at accepted
      exact (sourceStep_withoutKeySwitch parameters requests query values slot fits before current world frameFits first).trans
        (ih current accepted)

theorem collectSourceClaims_withoutKeySwitch (state : State) (parameters : ℕ → BatchParameters) (requests : Vector Request)
    (query : RawQuery) (values : Vector Row) (after : SourceProgress) (world : World)
    (fits : LookupClaimFramesFit query values)
    (accepted : (run (collectSourceClaims state parameters requests query values) world).run.1 = some after) :
    NativeRootExtensionMentions.ExtendsWithoutKeySwitch state.parent after.state.parent := by
  unfold collectSourceClaims at accepted
  split at accepted
  · exact sourceClaimLoop_withoutKeySwitch parameters requests query values state.sources.property _ _ after world fits accepted
  · contradiction

theorem collectSourceClaims_extends (state : State) (parameters : ℕ → BatchParameters) (requests : Vector Request)
    (query : RawQuery) (values : Vector Row) (after : SourceProgress) (world : World)
    (fits : LookupClaimFramesFit query values)
    (accepted : (run (collectSourceClaims state parameters requests query values) world).run.1 = some after) :
    NativeTranscriptExtension.Extends state.parent after.state.parent :=
  (collectSourceClaims_withoutKeySwitch state parameters requests query values after world fits accepted).extends

/-- The source stage derives the obligations before sealing. Every scope
after a failed used-slot or alias check rejects without opening a batch. -/
def verifyLookupSources (state : State) (parameters : ℕ → BatchParameters) (fuel : ℕ)
    (requests : Vector Request) (query : RawQuery) (values : Vector Row) (openings : List SourceOpening) :
    Program (Option Transcript) :=
  bind (collectSourceClaims state parameters requests query values) fun result =>
    result.elim (.pure none) fun after =>
      verifySourceRegistry after.state (fun slot => parameters slot.val) fuel openings

/-- Successful lookup source verification opens the registry obtained by
the actual used-slot collection, with each dispatch retained in the log. -/
theorem lookupSources_calls (state : State) (parameters : ℕ → BatchParameters) (fuel : ℕ)
    (requests : Vector Request) (query : RawQuery) (values : Vector Row) (openings : List SourceOpening)
    (fits : LookupClaimFramesFit query values) (framed : NativeTranscriptFraming.Framed state.parent)
    (world : World) (next : Transcript)
    (batchFits : ∀ after, (run (collectSourceClaims state parameters requests query values) world).run.1 =
      some after → SourceFramesFit after.state openings)
    (accepted : (run (verifyLookupSources state parameters fuel requests query values openings) world).run.1 =
      some next) :
    ∃ after, (run (collectSourceClaims state parameters requests query values) world).run.1 = some after ∧
      ∀ ordinal : Fin (usedGroups after.state).length,
        let group := (usedGroups after.state).get ordinal
        ∃ (opening : SourceOpening) (queries : BatchQueries) (claims : BatchClaims) (before : Transcript),
          openings[ordinal.val]? = some opening ∧ sourceQueries after.state group = some queries ∧
          sourceClaims after.state group = some claims ∧ NativeTranscriptFraming.Framed before ∧ before.profile = state.parent.profile ∧
          let params := parameters (NativeSourceRegistry.representative after.state.sources group).val
          (run (verifyFromParameters params fuel queries claims opening.responses before
            (sourceRoot after.state group) opening.columns) world).run.1 = true ∧
          (run (verifyFromParameters params fuel queries claims opening.responses before
            (sourceRoot after.state group) opening.columns) world).run.2.Sublist
            (run (verifyLookupSources state parameters fuel requests query values openings) world).run.2 := by
  unfold verifyLookupSources at accepted
  rw [OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
  cases collected : (run (collectSourceClaims state parameters requests query values) world).run.1 with
  | none =>
    rw [collected] at accepted
    contradiction
  | some after =>
    rw [collected, Option.elim_some] at accepted
    refine ⟨after, rfl, ?_⟩
    intro ordinal
    have extended := collectSourceClaims_extends state parameters requests query values after world fits collected
    obtain ⟨opening, queries, claims, before, atOpening, gotQueries, gotClaims, beforeFramed, profileEq, checked, logged⟩ :=
      sourceRegistry_call after.state (fun slot => parameters slot.val) fuel openings (batchFits after collected)
        (NativeTranscriptFraming.of_extension framed extended) world next accepted ordinal
    obtain ⟨_, _, _, afterProfile⟩ := extended
    refine ⟨opening, queries, claims, before, atOpening, gotQueries, gotClaims, beforeFramed, profileEq.trans afterProfile, checked, logged.trans ?_⟩
    unfold verifyLookupSources
    rw [OracleProgram.run_bind, ObservationReplay.run_bind, collected, Option.elim_some]
    exact List.sublist_append_right _ _

/-- Every retained source entry belongs to an actual accepted batch, and its
raw query and claim retain the same ordinal through matrix interpretation. -/
theorem lookupSources_entry_call (state : State) (parameters : ℕ → BatchParameters) (fuel : ℕ)
    (requests : Vector Request) (query : RawQuery) (values : Vector Row) (openings : List SourceOpening)
    (fits : LookupClaimFramesFit query values) (framed : NativeTranscriptFraming.Framed state.parent)
    (world : World) (next : Transcript) (after : SourceProgress)
    (collected : (run (collectSourceClaims state parameters requests query values) world).run.1 = some after)
    (batchFits : SourceFramesFit after.state openings)
    (accepted : (run (verifyLookupSources state parameters fuel requests query values openings) world).run.1 = some next)
    (entry : NativeDeferredOpeningBatch.Claim after.state.sources)
    (member : entry ∈ after.state.claims.val)
    (claim : Row) (queryEq : entry.query = wireQuery query) (claimEq : entry.values = wireRow claim) :
    let group := NativeSourceRegistry.group after.state.sources entry.slot
    let params := parameters (NativeSourceRegistry.representative after.state.sources group).val
    let root := sourceRoot after.state group
    ∃ (batchOrdinal : Fin (usedGroups after.state).length)
      (opening : SourceOpening) (queries : BatchQueries) (claims : BatchClaims) (before : Transcript)
      (checked : List (List (QueryPair params.width.val))) (ordinal : Fin checked.length),
      (usedGroups after.state).get batchOrdinal = group ∧ openings[batchOrdinal.val]? = some opening ∧
      sourceQueries after.state group = some queries ∧ sourceClaims after.state group = some claims ∧
      NativeTranscriptFraming.Framed before ∧ before.profile = state.parent.profile ∧
      (run (verifyFromParameters params fuel queries claims opening.responses before root opening.columns) world).run.1 = true ∧
      (run (verifyFromParameters params fuel queries claims opening.responses before root opening.columns) world).run.2.Sublist
        (run (verifyLookupSources state parameters fuel requests query values openings) world).run.2 ∧
      interpretBatch params.width.val params.numVariables.val queries claims = some checked ∧
      queries.val[ordinal.val]? = some query ∧ claims.val[ordinal.val]? = some claim ∧
      query.val.mapM (NativeBabyBearColumnChecks.interpretPair params.width.val) = some (checked.get ordinal) := by
  intro group params root
  obtain ⟨found, execution, calls⟩ := lookupSources_calls state parameters fuel requests query values openings
    fits framed world next (fun candidate same => by
      have equal := Option.some.inj (same.symm.trans collected)
      rwa [equal]) accepted
  have same := Option.some.inj (execution.symm.trans collected)
  subst found
  have inGroup : entry ∈ NativeDeferredOpeningBatch.groupClaims after.state group := by
    exact List.mem_filter.mpr ⟨member, by simp [group]⟩
  have used : group ∈ usedGroups after.state := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_finRange group, ?_⟩
    cases entries : NativeDeferredOpeningBatch.groupClaims after.state group with
    | nil => simp [entries] at inGroup
    | cons entry rest => rfl
  obtain ⟨position, inRange, groupAt⟩ := List.mem_iff_getElem.mp used
  let batchOrdinal : Fin (usedGroups after.state).length := ⟨position, inRange⟩
  have chosen : (usedGroups after.state).get batchOrdinal = group := groupAt
  have call := calls batchOrdinal
  dsimp only at call
  rw [chosen] at call
  obtain ⟨opening, queries, claims, before, atOpening, gotQueries, gotClaims, beforeFramed, profileEq, opened, logged⟩ := call
  obtain ⟨ordinal, atQuery, atClaim⟩ := sourceBatch_native_entry_ordinal after.state group entry inGroup queries claims
    gotQueries gotClaims query claim queryEq claimEq
  obtain ⟨_, g, _, claimsAccepted, _⟩ := NativeBabyBearColumnChecks.verifyFromParameters_origin params fuel
    queries claims opening.responses before root opening.columns world opened
  obtain ⟨checked, interpreted, _, _⟩ := NativeBabyBearColumnChecks.verifyBatchClaims_origin g params.width.val
    params.numVariables.val params.code.messageBlocks.val params.leftVariables.val fuel queries claims opening.responses
    before (InputIndexedOracle.sha512 world (contextInput params)) root params.code.blocks params.queries opening.columns
    world claimsAccepted
  obtain ⟨checkedOrdinal, positionEq, _, matrixQuery⟩ := interpretBatch_query_at _ _ queries claims
    checked interpreted ordinal query atQuery
  exact ⟨batchOrdinal, opening, queries, claims, before, checked, checkedOrdinal, chosen, atOpening, gotQueries, gotClaims, beforeFramed, profileEq,
    opened, logged, interpreted, by rwa [positionEq], by rwa [positionEq], matrixQuery⟩

/-- A used slot, including an alias, identifies the accepted batch for
its full context and root and the checked ordinal of its original row. -/
theorem lookupSources_used_call (state : State) (parameters : ℕ → BatchParameters) (fuel : ℕ)
    (requests : Vector Request) (query : RawQuery) (values : Vector Row) (openings : List SourceOpening)
    (fits : LookupClaimFramesFit query values) (framed : NativeTranscriptFraming.Framed state.parent)
    (world : World) (next : Transcript) (after : SourceProgress)
    (coherent : SourceContextCoherent parameters world state)
    (collected : (run (collectSourceClaims state parameters requests query values) world).run.1 = some after)
    (batchFits : SourceFramesFit after.state openings)
    (accepted : (run (verifyLookupSources state parameters fuel requests query values openings) world).run.1 = some next)
    (slot : Fin state.sources.val.length) (used : NativeSharedSourceClaims.used requests slot = true) :
    ∃ (key : NativeCanonicalLookupWire.Source) (claim : Row)
      (batchOrdinal : Fin (usedGroups after.state).length)
      (opening : SourceOpening) (queries : BatchQueries) (claims : BatchClaims) (before : Transcript),
      let group := (usedGroups after.state).get batchOrdinal
      let params := parameters (NativeSourceRegistry.representative after.state.sources group).val
      state.sources.val[slot.val]? = some key ∧ values.val[slot.val]? = some claim ∧
      InputIndexedOracle.sha512 world (contextInput params) = key.1 ∧ sourceRoot after.state group = key.2 ∧
      openings[batchOrdinal.val]? = some opening ∧
      sourceQueries after.state group = some queries ∧ sourceClaims after.state group = some claims ∧
      NativeTranscriptFraming.Framed before ∧ before.profile = state.parent.profile ∧
      (run (verifyFromParameters params fuel queries claims opening.responses before key.2 opening.columns) world).run.1 = true ∧
      (run (verifyFromParameters params fuel queries claims opening.responses before key.2 opening.columns) world).run.2.Sublist
        (run (verifyLookupSources state parameters fuel requests query values openings) world).run.2 ∧
      ∃ (checked : List (List (QueryPair params.width.val))) (ordinal : Fin checked.length),
        interpretBatch params.width.val params.numVariables.val queries claims = some checked ∧
        queries.val[ordinal.val]? = some query ∧ claims.val[ordinal.val]? = some claim ∧
        query.val.mapM (NativeBabyBearColumnChecks.interpretPair params.width.val) = some (checked.get ordinal) := by
  obtain ⟨key, claim, keyAt, claimAt, entry, member, keyEq, queryEq, claimEq⟩ :=
    collectSourceClaims_covers state parameters requests query values after world coherent collected slot used
  obtain ⟨batchOrdinal, opening, queries, claims, before, checked, ordinal, chosen, atOpening, gotQueries, gotClaims, beforeFramed, profileEq,
    opened, logged, interpreted, atQuery, atClaim, checkedQuery⟩ :=
    lookupSources_entry_call state parameters fuel requests query values openings fits framed world next after
      collected batchFits accepted entry member claim queryEq claimEq
  let group := (usedGroups after.state).get batchOrdinal
  let representative := NativeSourceRegistry.representative after.state.sources group
  have groupEq : group = NativeSourceRegistry.group after.state.sources entry.slot := chosen
  have representativeKey : after.state.sources.val.get representative = key := by
    change after.state.sources.val.get (NativeSourceRegistry.representative after.state.sources group) = key
    rw [groupEq]
    exact (NativeSourceRegistry.owner_key after.state.sources entry.slot).trans keyEq
  have rootEq : sourceRoot after.state group = key.2 := congrArg Prod.snd representativeKey
  have sameSources := collectSourceClaims_sources state parameters requests query values after world collected
  have actualKey : after.state.sources.val[representative.val]? = some key := by
    apply List.getElem?_eq_some_iff.mpr
    exact ⟨representative.isLt, representativeKey⟩
  have sameAt := congrArg (fun registry : Vector NativeCanonicalLookupWire.Source => registry.val[representative.val]?) sameSources
  have initialKey := sameAt.symm.trans actualKey
  have contextEq := (coherent representative.val key initialKey).symm
  refine ⟨key, claim, batchOrdinal, opening, queries, claims, before, keyAt, claimAt, contextEq, rootEq,
    atOpening, by rwa [chosen], by rwa [chosen], beforeFramed, profileEq, ?_⟩
  let Witness (candidate : Fin (NativeSourceRegistry.groupCount after.state.sources)) : Prop :=
    let params := parameters (NativeSourceRegistry.representative after.state.sources candidate).val
    let root := sourceRoot after.state candidate
    (run (verifyFromParameters params fuel queries claims opening.responses before root opening.columns) world).run.1 = true ∧
    (run (verifyFromParameters params fuel queries claims opening.responses before root opening.columns) world).run.2.Sublist
      (run (verifyLookupSources state parameters fuel requests query values openings) world).run.2 ∧
    ∃ (checked : List (List (QueryPair params.width.val))) (ordinal : Fin checked.length),
      interpretBatch params.width.val params.numVariables.val queries claims = some checked ∧
      queries.val[ordinal.val]? = some query ∧ claims.val[ordinal.val]? = some claim ∧
      query.val.mapM (NativeBabyBearColumnChecks.interpretPair params.width.val) = some (checked.get ordinal)
  have result : Witness (NativeSourceRegistry.group after.state.sources entry.slot) :=
    ⟨opened, logged, checked, ordinal, interpreted, atQuery, atClaim, checkedQuery⟩
  rw [← rootEq]
  exact (congrArg Witness chosen).mpr result


theorem acceptedLookupSources_fieldBeforeIndex (state : State) (parameters : ℕ → BatchParameters) (fuel : ℕ)
    (requests : Vector Request) (query : RawQuery) (values : Vector Row) (openings : List SourceOpening)
    (fits : LookupClaimFramesFit query values) (framed : NativeTranscriptFraming.Framed state.parent)
    (world : World) (next : Transcript)
    (batchFits : ∀ after, (run (collectSourceClaims state parameters requests query values) world).run.1 =
      some after → SourceFramesFit after.state openings)
    (accepted : (run (verifyLookupSources state parameters fuel requests query values openings) world).run.1 = some next) :
    FieldBeforeIndex (run (verifyLookupSources state parameters fuel requests query values openings) world).run.2 := by
  unfold verifyLookupSources at accepted ⊢
  apply fieldBeforeIndex_bind _ _ world
  · exact FieldBeforeIndex.of_noIndex _ (fun input offset bytes _ _ _ =>
      collectSourceClaims_noOutput state parameters requests query values world input offset bytes)
  · rw [OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
    cases collected : (run (collectSourceClaims state parameters requests query values) world).run.1 with
    | none => rw [collected] at accepted; contradiction
    | some after =>
      rw [collected, Option.elim_some] at accepted
      exact acceptedSourceRegistry_fieldBeforeIndex after.state (fun slot => parameters slot.val) fuel openings
        (batchFits after collected) (NativeTranscriptFraming.of_extension framed
          (collectSourceClaims_extends state parameters requests query values after world fits collected)) world next accepted

theorem lookupSources_columnKeyBudget (state : State) (parameters : ℕ → BatchParameters) (fuel : ℕ)
    (requests : Vector Request) (query : RawQuery) (values : Vector Row) (openings : List SourceOpening)
    (fits : LookupClaimFramesFit query values) (framed : NativeTranscriptFraming.Framed state.parent)
    (world : World) (batchFits : ∀ after,
      (run (collectSourceClaims state parameters requests query values) world).run.1 = some after →
      SourceFramesFit after.state openings) :
    ColumnKeyBudget (verifyLookupSources state parameters fuel requests query values openings) world 0 := by
  unfold verifyLookupSources
  apply ColumnKeyBudget.bind _ _ world 0 0 (collectSourceClaims_columnKeyBudget state parameters requests query values world)
  cases accepted : (run (collectSourceClaims state parameters requests query values) world).run.1 with
  | none => exact ColumnKeyBudget.pure none world 0
  | some after =>
    have extended := collectSourceClaims_extends state parameters requests query values after world fits accepted
    exact sourceRegistry_columnKeyBudget after.state (fun slot => parameters slot.val) fuel openings
      (batchFits after accepted) (NativeTranscriptFraming.of_extension framed extended) world

open ClosedByteMachineBabyBearFieldWork (OpeningKeyBudget roleGeometry roleRate) in
theorem lookupSources_openingKeyBudget_min (state : State) (parameters : ℕ → BatchParameters)
    (role : NativeBrakedownCalibration.Role)
    (built : ∀ index < state.sources.val.length,
      NativeBrakedownParameters.build NativeGoldBlockCode.description (parameters index) = some (roleGeometry role))
    (fuel : ℕ) (requests : Vector Request) (query : RawQuery) (values : Vector Row) (openings : List SourceOpening)
    (fits : LookupClaimFramesFit query values) (framed : NativeTranscriptFraming.Framed state.parent)
    (world : World) (batchFits : ∀ after,
      (run (collectSourceClaims state parameters requests query values) world).run.1 = some after →
      SourceFramesFit after.state openings) :
    OpeningKeyBudget state.parent.profile (verifyLookupSources state parameters fuel requests query values openings) world
      (((min openings.length state.sources.val.length : ℕ) : ENNReal) * roleRate role) := by
  unfold verifyLookupSources
  let budget := ((min openings.length state.sources.val.length : ℕ) : ENNReal) * roleRate role
  have collectBudget : OpeningKeyBudget state.parent.profile
      (collectSourceClaims state parameters requests query values) world 0 := by
    refine ⟨∅, by simp, ?_⟩
    intro request offset bytes _ _ observed
    exact False.elim
      (collectSourceClaims_noOutput state parameters requests query values world request.key offset bytes observed)
  change OpeningKeyBudget state.parent.profile _ world budget
  rw [← zero_add budget]
  apply OpeningKeyBudget.bind state.parent.profile world _ _ 0 budget collectBudget
  cases accepted : (run (collectSourceClaims state parameters requests query values) world).run.1 with
  | none => exact OpeningKeyBudget.pure state.parent.profile none world budget
  | some after =>
    have extended := collectSourceClaims_extends state parameters requests query values after world fits accepted
    have sourcesEq := collectSourceClaims_sources state parameters requests query values after world accepted
    have covered := sourceRegistry_openingKeyBudget_min after.state (fun slot => parameters slot.val)
      role (fun slot => built slot.val (by simpa only [sourcesEq] using slot.isLt)) fuel openings
      (batchFits after accepted) (NativeTranscriptFraming.of_extension framed extended) world
    obtain ⟨_, _, _, profileEq⟩ := extended
    rw [profileEq] at covered
    have budgetEq : min openings.length after.state.sources.val.length =
        min openings.length state.sources.val.length := by rw [sourcesEq]
    rwa [budgetEq] at covered

theorem lookupSources_batchIndexKeyBudget_min (state : State) (parameters : ℕ → BatchParameters) (fuel : ℕ)
    (requests : Vector Request) (query : RawQuery) (values : Vector Row) (openings : List SourceOpening)
    (fits : LookupClaimFramesFit query values) (framed : NativeTranscriptFraming.Framed state.parent)
    (world : World) (batchFits : ∀ after,
      (run (collectSourceClaims state parameters requests query values) world).run.1 = some after →
      SourceFramesFit after.state openings) :
    KeyBudget (verifyLookupSources state parameters fuel requests query values openings) world (min openings.length state.sources.val.length) := by
  unfold verifyLookupSources
  have collectBudget : KeyBudget (collectSourceClaims state parameters requests query values) world 0 := by
    refine ⟨∅, by simp, ?_⟩
    intro input _ offset bytes _ _ observed
    exact False.elim (collectSourceClaims_noOutput state parameters requests query values world input offset bytes observed)
  rw [← Nat.zero_add (min openings.length state.sources.val.length)]
  apply KeyBudget.bind _ _ world 0 (min openings.length state.sources.val.length) collectBudget
  cases accepted : (run (collectSourceClaims state parameters requests query values) world).run.1 with
  | none => exact KeyBudget.pure none world (min openings.length state.sources.val.length)
  | some after =>
    have extended := collectSourceClaims_extends state parameters requests query values after world fits accepted
    rw [← show after.state.sources = state.sources from collectSourceClaims_sources
      state parameters requests query values after world accepted]
    exact sourceRegistry_batchIndexKeyBudget_min after.state (fun slot => parameters slot.val) fuel openings
      (batchFits after accepted) (NativeTranscriptFraming.of_extension framed extended) world

theorem lookupSources_batchIndexKeyBudget (state : State) (parameters : ℕ → BatchParameters) (fuel : ℕ)
    (requests : Vector Request) (query : RawQuery) (values : Vector Row) (openings : List SourceOpening)
    (fits : LookupClaimFramesFit query values) (framed : NativeTranscriptFraming.Framed state.parent)
    (world : World) (batchFits : ∀ after,
      (run (collectSourceClaims state parameters requests query values) world).run.1 = some after →
      SourceFramesFit after.state openings) :
    KeyBudget (verifyLookupSources state parameters fuel requests query values openings) world openings.length := by
  obtain ⟨keys, size, covered⟩ := lookupSources_batchIndexKeyBudget_min state parameters fuel requests query values openings fits framed world batchFits
  exact ⟨keys, size.trans (Nat.min_le_left _ _), covered⟩

/-- Run the checked helpers, derive the source obligations from the
lookup requests, and verify the resulting deferred registry. -/
def verifySharedLookupOpenings (helper : BatchParameters) (helperFuel : ℕ) (helperQuery : RawQuery)
    (repetitions : List ℕ) (roots : List Digest) (helperClaims : List Row)
    (helpers : List (NativeBabyBearSingleOpening.Responses × List Column))
    (state : State) (parameters : ℕ → BatchParameters) (sourceFuel : ℕ)
    (requests : Vector Request) (sourceQuery : RawQuery) (sourceValues : Vector Row)
    (openings : List SourceOpening) : Program (Option Transcript) :=
  bind (NativeBabyBearSingleOpening.verifySharedHelpers helper helperFuel helperQuery repetitions roots helperClaims
    helpers state.parent) (fun result => result.elim (.pure none) fun parent =>
      verifyLookupSources { state with parent := parent } parameters sourceFuel requests sourceQuery sourceValues openings)

theorem sharedLookupOpenings_columnKeyBudget (helper : BatchParameters) (helperFuel : ℕ) (helperQuery : RawQuery)
    (repetitions : List ℕ) (roots : List Digest) (helperClaims : List Row)
    (helpers : List (NativeBabyBearSingleOpening.Responses × List Column))
    (helperFits : ∀ items, NativeBabyBearSingleOpening.checkedHelperItems repetitions roots helperClaims helpers = some items →
      ∀ item ∈ items, (NativeBabyBearSingleOpening.queryBytes item.root helperQuery item.claim).length <
        TranscriptFrame.lengthLimit ∧
        (NativeBabyBearSingleOpening.responsesCodec.encode item.responses).length < TranscriptFrame.lengthLimit)
    (state : State) (parameters : ℕ → BatchParameters) (sourceFuel : ℕ)
    (requests : Vector Request) (sourceQuery : RawQuery) (sourceValues : Vector Row) (openings : List SourceOpening)
    (sourceFits : LookupClaimFramesFit sourceQuery sourceValues)
    (framed : NativeTranscriptFraming.Framed state.parent) (world : World)
    (batchFits : ∀ parent after,
      (run (collectSourceClaims { state with parent := parent } parameters requests sourceQuery sourceValues) world).run.1 =
        some after → SourceFramesFit after.state openings) :
    ColumnKeyBudget (verifySharedLookupOpenings helper helperFuel helperQuery repetitions roots helperClaims helpers
      state parameters sourceFuel requests sourceQuery sourceValues openings) world repetitions.sum := by
  exact NativeBabyBearSingleIndexCut.ColumnKeyBudget.afterSharedHelpers helper helperFuel helperQuery repetitions roots
    helperClaims helpers helperFits state.parent framed world
    (fun parent => verifyLookupSources { state with parent := parent } parameters sourceFuel requests sourceQuery
      sourceValues openings) 0
    (fun parent nextFramed => lookupSources_columnKeyBudget { state with parent := parent } parameters sourceFuel
      requests sourceQuery sourceValues openings sourceFits nextFramed world (batchFits parent))

open NativeBabyBearSingleOpening (queryBytes responsesCodec) in
theorem helperLoop_batchIndexKeyBudget (parameters : BatchParameters) (fuel : ℕ)
    (query : RawQuery) (items : List NativeBabyBearSingleOpening.HelperOpening)
    (fits : ∀ item ∈ items, (queryBytes item.root query item.claim).length < TranscriptFrame.lengthLimit ∧
      (responsesCodec.encode item.responses).length < TranscriptFrame.lengthLimit)
    (parent : Transcript) (framed : NativeTranscriptFraming.Framed parent) (world : World) :
    KeyBudget (NativeBabyBearSingleOpening.verifyHelperLoop parameters fuel query items parent)
      world 0 := by
  induction items generalizing parent with
  | nil => exact KeyBudget.pure (some parent) world 0
  | cons item rest ih =>
    let first := NativeBabyBearSingleOpening.verifyFromParametersTranscript parameters fuel query item.claim
      item.responses parent item.root item.columns
    let tail : Option Transcript → Program (Option Transcript)
      | none => .pure none
      | some next => NativeBabyBearSingleOpening.verifyHelperLoop parameters fuel query rest next
    obtain ⟨queryFit, responseFit⟩ := fits item List.mem_cons_self
    have headBudget := KeyBudget.single parameters fuel query item.claim item.responses parent
      item.root item.columns framed queryFit responseFit world
    have tailBudget : KeyBudget (tail (run first world).run.1) world 0 := by
      cases result : (run first world).run.1 with
      | none => exact KeyBudget.pure none world _
      | some next =>
        have extended := NativeBabyBearSingleOpening.verifyFromParametersTranscript_extends parameters fuel query
          item.claim item.responses parent item.root item.columns world next queryFit responseFit result
        exact ih (fun part present => fits part (List.mem_cons_of_mem _ present)) next
          (NativeTranscriptFraming.of_extension framed extended)
    change KeyBudget (OracleProgram.bind first tail) world 0
    exact KeyBudget.bind first tail world 0 0 headBudget tailBudget

open NativeBabyBearSingleOpening (queryBytes responsesCodec) in
theorem sharedHelpers_batchIndexKeyBudget (parameters : BatchParameters) (fuel : ℕ)
    (query : RawQuery) (repetitions : List ℕ) (roots : List Digest) (claims : List Row)
    (openings : List (NativeBabyBearSingleOpening.Responses × List Column))
    (fits : ∀ items, NativeBabyBearSingleOpening.checkedHelperItems repetitions roots claims openings = some items →
      ∀ item ∈ items, (queryBytes item.root query item.claim).length < TranscriptFrame.lengthLimit ∧
        (responsesCodec.encode item.responses).length < TranscriptFrame.lengthLimit)
    (parent : Transcript) (framed : NativeTranscriptFraming.Framed parent) (world : World) :
    KeyBudget (NativeBabyBearSingleOpening.verifySharedHelpers parameters fuel query repetitions roots claims openings parent)
      world 0 := by
  unfold NativeBabyBearSingleOpening.verifySharedHelpers
  split
  · exact KeyBudget.pure none world _
  next items built =>
    exact helperLoop_batchIndexKeyBudget parameters fuel query items (fits items built) parent framed world

open ClosedByteMachineBabyBearFieldWork (OpeningKeyBudget roleGeometry roleRate) in
theorem sharedLookupOpenings_openingKeyBudget (helper : BatchParameters) (helperFuel : ℕ) (helperQuery : RawQuery)
    (helperRole sourceRole : NativeBrakedownCalibration.Role)
    (helperBuilt : NativeBrakedownParameters.build NativeGoldBlockCode.description helper =
      some (roleGeometry helperRole))
    (repetitions : List ℕ) (roots : List Digest) (helperClaims : List Row)
    (helpers : List (NativeBabyBearSingleOpening.Responses × List Column))
    (helperFits : ∀ items, NativeBabyBearSingleOpening.checkedHelperItems repetitions roots helperClaims helpers = some items →
      ∀ item ∈ items, (NativeBabyBearSingleOpening.queryBytes item.root helperQuery item.claim).length <
        TranscriptFrame.lengthLimit ∧
        (NativeBabyBearSingleOpening.responsesCodec.encode item.responses).length < TranscriptFrame.lengthLimit)
    (state : State) (parameters : ℕ → BatchParameters) (sourceFuel : ℕ)
    (sourceBuilt : ∀ index < state.sources.val.length,
      NativeBrakedownParameters.build NativeGoldBlockCode.description (parameters index) = some (roleGeometry sourceRole))
    (requests : Vector Request) (sourceQuery : RawQuery) (sourceValues : Vector Row) (openings : List SourceOpening)
    (sourceFits : LookupClaimFramesFit sourceQuery sourceValues)
    (framed : NativeTranscriptFraming.Framed state.parent) (world : World)
    (batchFits : ∀ parent after,
      (run (collectSourceClaims { state with parent := parent } parameters requests sourceQuery sourceValues) world).run.1 =
        some after → SourceFramesFit after.state openings) :
    OpeningKeyBudget state.parent.profile
      (verifySharedLookupOpenings helper helperFuel helperQuery repetitions roots helperClaims helpers
        state parameters sourceFuel requests sourceQuery sourceValues openings) world
      ((repetitions.sum : ENNReal) * roleRate helperRole +
        (((min openings.length state.sources.val.length : ℕ) : ENNReal) * roleRate sourceRole)) := by
  unfold verifySharedLookupOpenings
  let first := NativeBabyBearSingleOpening.verifySharedHelpers helper helperFuel helperQuery repetitions roots
    helperClaims helpers state.parent
  apply OpeningKeyBudget.bind state.parent.profile world first _ _ _
    (OpeningKeyBudget.sharedHelpers helper helperFuel helperRole helperBuilt helperQuery repetitions
      roots helperClaims helpers helperFits state.parent framed world)
  cases accepted : (run first world).run.1 with
  | none => exact OpeningKeyBudget.pure state.parent.profile none world _
  | some parent =>
    have extended := NativeBabyBearSingleOpening.verifySharedHelpers_extends helper helperFuel helperQuery
      repetitions roots helperClaims helpers state.parent world parent helperFits accepted
    have covered := lookupSources_openingKeyBudget_min { state with parent := parent } parameters sourceRole sourceBuilt
      sourceFuel requests sourceQuery sourceValues openings sourceFits
      (NativeTranscriptFraming.of_extension framed extended) world (batchFits parent)
    obtain ⟨_, _, _, profileEq⟩ := extended
    change OpeningKeyBudget parent.profile _ world _ at covered
    rw [profileEq] at covered
    exact covered

theorem sharedLookupOpenings_batchIndexKeyBudget_min (helper : BatchParameters) (helperFuel : ℕ) (helperQuery : RawQuery)
    (repetitions : List ℕ) (roots : List Digest) (helperClaims : List Row)
    (helpers : List (NativeBabyBearSingleOpening.Responses × List Column))
    (helperFits : ∀ items, NativeBabyBearSingleOpening.checkedHelperItems repetitions roots helperClaims helpers = some items →
      ∀ item ∈ items, (NativeBabyBearSingleOpening.queryBytes item.root helperQuery item.claim).length <
        TranscriptFrame.lengthLimit ∧
        (NativeBabyBearSingleOpening.responsesCodec.encode item.responses).length < TranscriptFrame.lengthLimit)
    (state : State) (parameters : ℕ → BatchParameters) (sourceFuel : ℕ)
    (requests : Vector Request) (sourceQuery : RawQuery) (sourceValues : Vector Row) (openings : List SourceOpening)
    (sourceFits : LookupClaimFramesFit sourceQuery sourceValues)
    (framed : NativeTranscriptFraming.Framed state.parent) (world : World)
    (batchFits : ∀ parent after,
      (run (collectSourceClaims { state with parent := parent } parameters requests sourceQuery sourceValues) world).run.1 =
        some after → SourceFramesFit after.state openings) :
    KeyBudget (verifySharedLookupOpenings helper helperFuel helperQuery repetitions roots helperClaims helpers
      state parameters sourceFuel requests sourceQuery sourceValues openings) world (min openings.length state.sources.val.length) := by
  unfold verifySharedLookupOpenings
  let first := NativeBabyBearSingleOpening.verifySharedHelpers helper helperFuel helperQuery repetitions roots
    helperClaims helpers state.parent
  rw [← Nat.zero_add (min openings.length state.sources.val.length)]
  apply KeyBudget.bind first _ world 0 (min openings.length state.sources.val.length)
    (sharedHelpers_batchIndexKeyBudget helper helperFuel helperQuery repetitions roots helperClaims helpers
      helperFits state.parent framed world)
  cases accepted : (run first world).run.1 with
  | none => exact KeyBudget.pure none world _
  | some parent =>
    have extended := NativeBabyBearSingleOpening.verifySharedHelpers_extends helper helperFuel helperQuery
      repetitions roots helperClaims helpers state.parent world parent helperFits accepted
    exact lookupSources_batchIndexKeyBudget_min { state with parent := parent } parameters sourceFuel
      requests sourceQuery sourceValues openings sourceFits
      (NativeTranscriptFraming.of_extension framed extended) world (batchFits parent)

theorem sharedLookupOpenings_batchIndexKeyBudget (helper : BatchParameters) (helperFuel : ℕ) (helperQuery : RawQuery)
    (repetitions : List ℕ) (roots : List Digest) (helperClaims : List Row)
    (helpers : List (NativeBabyBearSingleOpening.Responses × List Column))
    (helperFits : ∀ items, NativeBabyBearSingleOpening.checkedHelperItems repetitions roots helperClaims helpers = some items →
      ∀ item ∈ items, (NativeBabyBearSingleOpening.queryBytes item.root helperQuery item.claim).length <
        TranscriptFrame.lengthLimit ∧
        (NativeBabyBearSingleOpening.responsesCodec.encode item.responses).length < TranscriptFrame.lengthLimit)
    (state : State) (parameters : ℕ → BatchParameters) (sourceFuel : ℕ)
    (requests : Vector Request) (sourceQuery : RawQuery) (sourceValues : Vector Row) (openings : List SourceOpening)
    (sourceFits : LookupClaimFramesFit sourceQuery sourceValues)
    (framed : NativeTranscriptFraming.Framed state.parent) (world : World)
    (batchFits : ∀ parent after,
      (run (collectSourceClaims { state with parent := parent } parameters requests sourceQuery sourceValues) world).run.1 =
        some after → SourceFramesFit after.state openings) :
    KeyBudget (verifySharedLookupOpenings helper helperFuel helperQuery repetitions roots helperClaims helpers
      state parameters sourceFuel requests sourceQuery sourceValues openings) world openings.length := by
  obtain ⟨keys, size, covered⟩ := sharedLookupOpenings_batchIndexKeyBudget_min helper helperFuel helperQuery repetitions roots helperClaims helpers helperFits state parameters sourceFuel
    requests sourceQuery sourceValues openings sourceFits framed world batchFits
  exact ⟨keys, size.trans (Nat.min_le_left _ _), covered⟩

theorem acceptedSharedLookupOpenings_fieldBeforeIndex (helper : BatchParameters) (helperFuel : ℕ) (helperQuery : RawQuery)
    (repetitions : List ℕ) (roots : List Digest) (helperClaims : List Row)
    (helpers : List (NativeBabyBearSingleOpening.Responses × List Column))
    (helperFits : ∀ items, NativeBabyBearSingleOpening.checkedHelperItems repetitions roots helperClaims helpers = some items →
      ∀ item ∈ items, (NativeBabyBearSingleOpening.queryBytes item.root helperQuery item.claim).length <
        TranscriptFrame.lengthLimit ∧
        (NativeBabyBearSingleOpening.responsesCodec.encode item.responses).length < TranscriptFrame.lengthLimit)
    (state : State) (parameters : ℕ → BatchParameters) (sourceFuel : ℕ)
    (requests : Vector Request) (sourceQuery : RawQuery) (sourceValues : Vector Row) (openings : List SourceOpening)
    (sourceFits : LookupClaimFramesFit sourceQuery sourceValues)
    (framed : NativeTranscriptFraming.Framed state.parent) (world : World) (next : Transcript)
    (batchFits : ∀ parent after,
      (run (collectSourceClaims { state with parent := parent } parameters requests sourceQuery sourceValues) world).run.1 =
        some after → SourceFramesFit after.state openings)
    (accepted : (run (verifySharedLookupOpenings helper helperFuel helperQuery repetitions roots helperClaims helpers
      state parameters sourceFuel requests sourceQuery sourceValues openings) world).run.1 = some next) :
    FieldBeforeIndex (run (verifySharedLookupOpenings helper helperFuel helperQuery repetitions roots helperClaims helpers
      state parameters sourceFuel requests sourceQuery sourceValues openings) world).run.2 := by
  unfold verifySharedLookupOpenings at accepted ⊢
  let first := NativeBabyBearSingleOpening.verifySharedHelpers helper helperFuel helperQuery repetitions roots
    helperClaims helpers state.parent
  apply fieldBeforeIndex_bind first _ world
    (NativeBabyBearBatchIndexKey.fieldBeforeIndex_of_zero_budget _ world
      (sharedHelpers_batchIndexKeyBudget helper helperFuel helperQuery repetitions roots helperClaims helpers
        helperFits state.parent framed world))
  rw [OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
  cases result : (run first world).run.1 with
  | none =>
    change (run (((run first world).run.1).elim (.pure none) _) world).run.1 = some next at accepted
    rw [result] at accepted
    contradiction
  | some parent =>
    change (run (((run first world).run.1).elim (.pure none) _) world).run.1 = some next at accepted
    rw [result, Option.elim_some] at accepted
    have extended := NativeBabyBearSingleOpening.verifySharedHelpers_extends helper helperFuel helperQuery
      repetitions roots helperClaims helpers state.parent world parent helperFits result
    exact acceptedLookupSources_fieldBeforeIndex { state with parent := parent } parameters sourceFuel requests
      sourceQuery sourceValues openings sourceFits (NativeTranscriptFraming.of_extension framed extended)
      world next (batchFits parent) accepted

/-- The accepted lookup opening phase contains every checked helper
call at its original ordinal, with its actual input transcript and log. -/
theorem sharedLookupOpenings_helper_calls (helper : BatchParameters) (helperFuel : ℕ) (helperQuery : RawQuery)
    (repetitions : List ℕ) (roots : List Digest) (helperClaims : List Row)
    (helpers : List (NativeBabyBearSingleOpening.Responses × List Column))
    (state : State) (parameters : ℕ → BatchParameters) (sourceFuel : ℕ)
    (requests : Vector Request) (sourceQuery : RawQuery) (sourceValues : Vector Row)
    (openings : List SourceOpening) (world : World) (terminal : Transcript)
    (framed : NativeTranscriptFraming.Framed state.parent)
    (fits : ∀ items, NativeBabyBearSingleOpening.checkedHelperItems repetitions roots helperClaims helpers = some items →
      ∀ item ∈ items, (NativeBabyBearSingleOpening.queryBytes item.root helperQuery item.claim).length <
        TranscriptFrame.lengthLimit ∧
        (NativeBabyBearSingleOpening.responsesCodec.encode item.responses).length < TranscriptFrame.lengthLimit)
    (accepted : (run (verifySharedLookupOpenings helper helperFuel helperQuery repetitions roots helperClaims helpers
      state parameters sourceFuel requests sourceQuery sourceValues openings) world).run.1 = some terminal) :
    let program := verifySharedLookupOpenings helper helperFuel helperQuery repetitions roots helperClaims helpers
      state parameters sourceFuel requests sourceQuery sourceValues openings
    ∃ items, NativeBabyBearSingleOpening.checkedHelperItems repetitions roots helperClaims helpers = some items ∧
      items.length = repetitions.sum ∧
      ∀ ordinal : Fin items.length,
        let item := items.get ordinal
        ∃ before, NativeTranscriptFraming.Framed before ∧
          (run (NativeBabyBearSingleOpening.verifyFromParameters helper helperFuel helperQuery item.claim item.responses
            before item.root item.columns) world).run.1 = true ∧
          (run (NativeBabyBearSingleOpening.verifyFromParameters helper helperFuel helperQuery item.claim item.responses
            before item.root item.columns) world).run.2.Sublist (run program world).run.2 := by
  intro program
  have unfolded := accepted
  unfold verifySharedLookupOpenings NativeBabyBearSingleOpening.verifySharedHelpers at unfolded
  cases built : NativeBabyBearSingleOpening.checkedHelperItems repetitions roots helperClaims helpers with
  | none =>
    rw [built] at unfolded
    contradiction
  | some items =>
    rw [built, OracleProgram.run_bind, ObservationReplay.run_bind] at unfolded
    cases helpersDone : (run (NativeBabyBearSingleOpening.verifyHelperLoop helper helperFuel helperQuery items state.parent)
        world).run.1 with
    | none =>
      rw [helpersDone] at unfolded
      contradiction
    | some after =>
      refine ⟨items, rfl, NativeBabyBearSingleOpening.checkedHelperItems_count _ _ _ _ _ built, ?_⟩
      intro ordinal
      obtain ⟨before, _, _, beforeFramed, _, checked, logged⟩ :=
        NativeBabyBearSingleOpening.verifyHelperLoop_call helper helperFuel helperQuery items state.parent world after
          framed (fits items built) helpersDone ordinal
      refine ⟨before, beforeFramed, checked, logged.trans ?_⟩
      unfold program verifySharedLookupOpenings NativeBabyBearSingleOpening.verifySharedHelpers
      rw [built, OracleProgram.run_bind, ObservationReplay.run_bind]
      exact List.sublist_append_left _ _

end FormalProof4FHE.HasteBoots.NativeBabyBearBatchTranscript
