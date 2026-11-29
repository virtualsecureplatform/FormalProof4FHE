module

public import FormalProof4FHE.HasteBoots.NativeBabyBearColumnChecks
public import FormalProof4FHE.HasteBoots.NativeBabyBearSingleFieldInput
public import FormalProof4FHE.HasteBoots.NativePrimeIndexExtension
import all Init.Data.String.Defs

@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeBabyBearSingleOpening

open NativeBabyBearColumnAuthentication (Column Row rowCodec)
open NativeBabyBearColumnChecks (BatchParameters RawQuery QueryPair interpretPair admitCode contextInput
  finishResponse prepareResponses structuredWeights verifyDraws)
open NativeBrakedownParameters (Geometry)
open NativeFields (BabyBear babyBearModulus)
open NativeRootMessage (Digest)
open NativeTranscript (Transcript utf8)
open InputIndexedOracle (Input World)
open OracleProgram (Program run bind)

abbrev Responses := Row × Row

def responsesCodec : NativePrefixCodec.Codec Responses := NativePrefixCodec.product rowCodec rowCodec

def queryBytes (root : Digest) (query : RawQuery) (claim : Row) : Input :=
  List.ofFn root ++
    (NativePrefixCodec.vector (NativePrefixCodec.product NativeBabyBearColumnChecks.rawMatrixCodec
      NativeBabyBearColumnChecks.rawMatrixCodec)).encode query ++ rowCodec.encode claim

def bindQuery (parent : Transcript) (context root : Digest) (query : RawQuery) (claim : Row) : Transcript :=
  NativeTranscript.appendBytes
    (NativeTranscript.appendBytes parent (utf8 "mw brakedown row-code v2") (List.ofFn context))
    (utf8 "mw commitment and query") (queryBytes root query claim)

def dimensions (g : Geometry) (width count : ℕ) (raw : Responses) (columns : List Column) : Bool :=
  decide (raw.1.val.length = width * g.columns ∧ raw.2.val.length = width * g.columns ∧
    columns ≠ [] ∧ columns.length ≤ min count g.blocks) &&
    columns.all fun column => decide (column.values.val.length = g.columnWords ∧ column.path.val.length = g.height + 1)

def random (g : Geometry) (fuel : ℕ) (parent : Transcript) : Program NativeFieldVector.Status :=
  NativePrimeRequest.request babyBearModulus fuel parent .vector NativeBabyBearSingleFieldInput.label g.randomCount

def bindResponses (parent : Transcript) (raw : Responses) : Transcript :=
  NativeTranscript.appendBytes parent (utf8 "mw linear responses") (responsesCodec.encode raw)

def claimMatches {width : ℕ} (left : ℕ) (query : List (QueryPair width)) (claim : Row) (raw : Responses) : Bool :=
  ((finishResponse left query raw.2.val).map fun finished =>
    decide (List.ofFn finished = claim.val.map NativeFieldRepresentation.babyValue)).getD false

def verifyResponses (g : Geometry) (width coefficientBlocks left : ℕ)
    (query : List (QueryPair width)) (claim : Row) (raw : Responses)
    (randomValues : List NativeFieldRepresentation.BabyWord) (parent : Transcript)
    (count : NativeUsizeMessage.Usize) (domain : NativeUsizeMessage.Usize) (root : Digest)
    (columns : List Column) : Program Bool :=
  let group := (structuredWeights (query.take left), raw.2.val)
  match prepareResponses g.height g.columns coefficientBlocks g.blockWidth width randomValues raw.1.val [group] with
  | none => .pure false
  | some encoded =>
    bind (NativeIndexRequest.request (bindResponses parent raw) NativeGoldPcsColumns.label domain count) fun result =>
      match result with
      | none => .pure false
      | some sampled =>
        match NativeGoldPcsDraws.typed g.height count.val sampled.draws with
        | none => .pure false
        | some indices =>
          bind (verifyDraws g width encoded root indices columns) fun accepted =>
            .pure (accepted && claimMatches left query claim raw)

/-- The schedule-5 single-opening core, with context hashing, native
BabyBear sampling, single-response binding and atomic column sampling. -/
def verifyFromParameters (parameters : BatchParameters) (fuel : ℕ)
    (query : RawQuery) (claim : Row) (raw : Responses) (parent : Transcript)
    (root : Digest) (columns : List Column) : Program Bool :=
  if admitCode parameters.code then
    match NativeBrakedownParameters.build NativeGoldBlockCode.description parameters with
    | none => .pure false
    | some g =>
      if dimensions g parameters.width.val parameters.queries.val raw columns &&
          decide (query.val.length = parameters.numVariables.val ∧ claim.val.length = parameters.width.val) then
        match query.val.mapM (interpretPair parameters.width.val) with
        | none => .pure false
        | some checked =>
          .hash (contextInput parameters) fun context =>
            let bound := bindQuery parent context root query claim
            bind (random g fuel bound) fun result =>
              match result with
              | .suspended _ => .pure false
              | .finished state next =>
                let values := state.values.map fun (value : ℕ) =>
                  NativeFieldRepresentation.babyOfValue (value : BabyBear)
                verifyResponses g parameters.width.val parameters.code.messageBlocks.val
                  parameters.leftVariables.val checked claim raw values next
                  parameters.queries parameters.code.blocks root columns
      else .pure false
  else .pure false

def verifyResponsesTranscript (g : Geometry) (width coefficientBlocks left : ℕ)
    (query : List (QueryPair width)) (claim : Row) (raw : Responses)
    (randomValues : List NativeFieldRepresentation.BabyWord) (parent : Transcript)
    (count : NativeUsizeMessage.Usize) (domain : NativeUsizeMessage.Usize) (root : Digest)
    (columns : List Column) : Program (Option Transcript) :=
  let group := (structuredWeights (query.take left), raw.2.val)
  match prepareResponses g.height g.columns coefficientBlocks g.blockWidth width randomValues raw.1.val [group] with
  | none => .pure none
  | some encoded =>
    bind (NativeIndexRequest.request (bindResponses parent raw) NativeGoldPcsColumns.label domain count) fun result =>
      match result with
      | none => .pure none
      | some sampled =>
        match NativeGoldPcsDraws.typed g.height count.val sampled.draws with
        | none => .pure none
        | some indices =>
          bind (verifyDraws g width encoded root indices columns) fun accepted =>
            if accepted && claimMatches left query claim raw then .pure (some sampled.transcript) else .pure none

/-- Advance the parent's transcript exactly through the successful
index response, so the next helper opening starts from the same parent. -/
def verifyFromParametersTranscript (parameters : BatchParameters) (fuel : ℕ)
    (query : RawQuery) (claim : Row) (raw : Responses) (parent : Transcript)
    (root : Digest) (columns : List Column) : Program (Option Transcript) :=
  if admitCode parameters.code then
    match NativeBrakedownParameters.build NativeGoldBlockCode.description parameters with
    | none => .pure none
    | some g =>
      if dimensions g parameters.width.val parameters.queries.val raw columns &&
          decide (query.val.length = parameters.numVariables.val ∧ claim.val.length = parameters.width.val) then
        match query.val.mapM (interpretPair parameters.width.val) with
        | none => .pure none
        | some checked =>
          .hash (contextInput parameters) fun context =>
            let bound := bindQuery parent context root query claim
            bind (random g fuel bound) fun result =>
              match result with
              | .suspended _ => .pure none
              | .finished state next =>
                let values := state.values.map fun (value : ℕ) =>
                  NativeFieldRepresentation.babyOfValue (value : BabyBear)
                verifyResponsesTranscript g parameters.width.val parameters.code.messageBlocks.val
                  parameters.leftVariables.val checked claim raw values next
                  parameters.queries parameters.code.blocks root columns
      else .pure none
  else .pure none

theorem verifyResponsesTranscript_run (g : Geometry) (width coefficientBlocks left : ℕ)
    (query : List (QueryPair width)) (claim : Row) (raw : Responses)
    (randomValues : List NativeFieldRepresentation.BabyWord) (parent : Transcript)
    (count domain : NativeUsizeMessage.Usize) (root : Digest) (columns : List Column) (world : World) :
    let packet := (run (verifyResponsesTranscript g width coefficientBlocks left query claim raw randomValues
      parent count domain root columns) world).run
    (run (verifyResponses g width coefficientBlocks left query claim raw randomValues parent count domain root columns)
      world).run = (packet.1.isSome, packet.2) := by
  unfold verifyResponsesTranscript verifyResponses
  dsimp only
  split
  · rfl
  · simp only [OracleProgram.run_bind, ObservationReplay.run_bind]
    split
    · rfl
    · split
      · rfl
      · simp only [OracleProgram.run_bind, ObservationReplay.run_bind]
        cases accepted : (run (verifyDraws g width _ root _ columns) world).run.1 &&
            claimMatches left query claim raw <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> rfl

theorem verifyFromParametersTranscript_run (parameters : BatchParameters) (fuel : ℕ)
    (query : RawQuery) (claim : Row) (raw : Responses) (parent : Transcript)
    (root : Digest) (columns : List Column) (world : World) :
    let packet := (run (verifyFromParametersTranscript parameters fuel query claim raw parent root columns) world).run
    (run (verifyFromParameters parameters fuel query claim raw parent root columns) world).run =
      (packet.1.isSome, packet.2) := by
  unfold verifyFromParametersTranscript verifyFromParameters
  dsimp only
  split
  · split
    · rfl
    · split
      · split
        · rfl
        · simp only [run, OracleProgram.run_bind, ObservationReplay.hash, ObservationReplay.run_bind,
            WriterT.run_mk, List.singleton_append]
          split
          · rfl
          · rw [verifyResponsesTranscript_run]
      · rfl
  · rfl

/-- Accepted single openings expose the actual completed field collector
and the continuation that verifies the response and sampled columns. -/
theorem accepted_origin (parameters : BatchParameters) (fuel : ℕ)
    (query : RawQuery) (claim : Row) (raw : Responses) (parent : Transcript)
    (root : Digest) (columns : List Column) (world : World)
    (accepted : (run (verifyFromParameters parameters fuel query claim raw parent root columns) world).run.1 = true) :
    ∃ g checked state next,
      NativeBrakedownParameters.build NativeGoldBlockCode.description parameters = some g ∧
      query.val.mapM (interpretPair parameters.width.val) = some checked ∧
      let context := InputIndexedOracle.sha512 world (contextInput parameters)
      let sampled := random g fuel (bindQuery parent context root query claim)
      let responses := verifyResponses g parameters.width.val parameters.code.messageBlocks.val
        parameters.leftVariables.val checked claim raw
        (state.values.map fun (value : ℕ) => NativeFieldRepresentation.babyOfValue (value : BabyBear)) next
        parameters.queries parameters.code.blocks root columns
      (run sampled world).run.1 = .finished state next ∧
      (run responses world).run.1 = true ∧
      (run (verifyFromParameters parameters fuel query claim raw parent root columns) world).run.2 =
        .hash (contextInput parameters) (List.ofFn context) ::
          ((run sampled world).run.2 ++ (run responses world).run.2) := by
  by_cases admitted : admitCode parameters.code = true
  · cases built : NativeBrakedownParameters.build NativeGoldBlockCode.description parameters with
    | none =>
      rw [verifyFromParameters, ite_eq_left admitted, built] at accepted
      change false = true at accepted
      contradiction
    | some g =>
      by_cases sized : (dimensions g parameters.width.val parameters.queries.val raw columns &&
          decide (query.val.length = parameters.numVariables.val ∧ claim.val.length = parameters.width.val)) = true
      · cases parsed : query.val.mapM (interpretPair parameters.width.val) with
        | none =>
          simp only [verifyFromParameters, ite_eq_left admitted, built, ite_eq_left sized, parsed] at accepted
          change false = true at accepted
          contradiction
        | some checked =>
          let context := InputIndexedOracle.sha512 world (contextInput parameters)
          let sampled := random g fuel (bindQuery parent context root query claim)
          cases status : (run sampled world).run.1 with
          | suspended state =>
            simp only [verifyFromParameters, ite_eq_left admitted, built, ite_eq_left sized, parsed,
              run, OracleProgram.run_bind, ObservationReplay.hash, ObservationReplay.run_bind, WriterT.run_mk] at accepted
            change (run (match (run sampled world).run.1 with
              | .suspended _ => .pure false
              | .finished state next =>
                verifyResponses g parameters.width.val parameters.code.messageBlocks.val parameters.leftVariables.val
                  checked claim raw (state.values.map fun (value : ℕ) => NativeFieldRepresentation.babyOfValue (value : BabyBear))
                  next parameters.queries parameters.code.blocks root columns) world).run.1 = true at accepted
            rw [status] at accepted
            change false = true at accepted
            contradiction
          | finished state next =>
            refine ⟨g, checked, state, next, rfl, rfl, status, ?_, ?_⟩
            · simp only [verifyFromParameters, ite_eq_left admitted, built, ite_eq_left sized, parsed,
                run, OracleProgram.run_bind, ObservationReplay.hash, ObservationReplay.run_bind, WriterT.run_mk] at accepted
              rw [show (run (random g fuel (bindQuery parent
                (InputIndexedOracle.sha512 world (contextInput parameters)) root query claim)) world).run.1 =
                  .finished state next from status] at accepted
              exact accepted
            · simp only [verifyFromParameters, ite_eq_left admitted, built, ite_eq_left sized, parsed,
                run, OracleProgram.run_bind, ObservationReplay.hash, ObservationReplay.run_bind, WriterT.run_mk,
                List.singleton_append]
              rw [show (run (random g fuel (bindQuery parent
                (InputIndexedOracle.sha512 world (contextInput parameters)) root query claim)) world).run.1 =
                  .finished state next from status]
      · simp only [verifyFromParameters, ite_eq_left admitted, built, ite_eq_right sized] at accepted
        change false = true at accepted
        contradiction
  · rw [verifyFromParameters, ite_eq_right admitted] at accepted
    change false = true at accepted
    contradiction

theorem bindQuery_extends (parent : Transcript) (context root : Digest) (query : RawQuery) (claim : Row)
    (fits : (queryBytes root query claim).length < TranscriptFrame.lengthLimit) :
    NativeTranscriptExtension.Extends parent (bindQuery parent context root query claim) := by
  have contextStep := NativeTranscriptExtension.absorb parent 1 (utf8 "mw brakedown row-code v2") (List.ofFn context)
    ⟨by change (utf8 "mw brakedown row-code v2").length < _; decide +kernel,
      by simp only [List.length_ofFn]; decide +kernel⟩
  apply contextStep.trans
  exact NativeTranscriptExtension.absorb _ 1 (utf8 "mw commitment and query") (queryBytes root query claim)
    ⟨by change (utf8 "mw commitment and query").length < _; decide +kernel, fits⟩

theorem bindResponses_extends (parent : Transcript) (raw : Responses)
    (fits : (responsesCodec.encode raw).length < TranscriptFrame.lengthLimit) :
    NativeTranscriptExtension.Extends parent (bindResponses parent raw) :=
  NativeTranscriptExtension.absorb parent 1 (utf8 "mw linear responses") (responsesCodec.encode raw)
    ⟨by change (utf8 "mw linear responses").length < _; decide +kernel, fits⟩

private theorem verifyResponsesTranscript_extends (g : Geometry) (width coefficientBlocks left : ℕ)
    (query : List (QueryPair width)) (claim : Row) (raw : Responses)
    (randomValues : List NativeFieldRepresentation.BabyWord) (parent : Transcript)
    (count domain : NativeUsizeMessage.Usize) (root : Digest) (columns : List Column)
    (world : World) (next : Transcript)
    (fits : (responsesCodec.encode raw).length < TranscriptFrame.lengthLimit)
    (accepted : (run (verifyResponsesTranscript g width coefficientBlocks left query claim raw randomValues parent
      count domain root columns) world).run.1 = some next) :
    NativeTranscriptExtension.Extends parent next := by
  unfold verifyResponsesTranscript at accepted
  dsimp only at accepted
  split at accepted
  · contradiction
  simp only [OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
  split at accepted
  · contradiction
  next sample sampled =>
    split at accepted
    · contradiction
    next draws _ =>
      simp only [OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
      split at accepted
      · change some sample.transcript = some next at accepted
        have equal := Option.some.inj accepted
        rw [← equal]
        exact (bindResponses_extends parent raw fits).trans
          (NativePrimeIndexExtension.index_accepted (bindResponses parent raw) NativeGoldPcsColumns.label domain count
            world sample (by decide +kernel) sampled)
      · contradiction

/-- Each successful helper extends the same framed parent and retains its
trusted profile, including through the single-field receipt and index reply. -/
theorem verifyFromParametersTranscript_extends (parameters : BatchParameters) (fuel : ℕ)
    (query : RawQuery) (claim : Row) (raw : Responses) (parent : Transcript)
    (root : Digest) (columns : List Column) (world : World) (next : Transcript)
    (queryFits : (queryBytes root query claim).length < TranscriptFrame.lengthLimit)
    (responseFits : (responsesCodec.encode raw).length < TranscriptFrame.lengthLimit)
    (accepted : (run (verifyFromParametersTranscript parameters fuel query claim raw parent root columns) world).run.1 = some next) :
    NativeTranscriptExtension.Extends parent next := by
  unfold verifyFromParametersTranscript at accepted
  split at accepted
  · split at accepted
    · contradiction
    next g built =>
      split at accepted
      · split at accepted
        · contradiction
        next checked parsed =>
          simp only [run, OracleProgram.run_bind, ObservationReplay.hash, ObservationReplay.run_bind, WriterT.run_mk] at accepted
          let context := InputIndexedOracle.sha512 world (contextInput parameters)
          let bound := bindQuery parent context root query claim
          split at accepted
          · contradiction
          next state collected finished =>
            have fieldExtends := NativePrimeIndexExtension.prime_finished babyBearModulus fuel bound .vector
              NativeBabyBearSingleFieldInput.label g.randomCount world
              (by decide +kernel) state collected finished
            exact ((bindQuery_extends parent context root query claim queryFits).trans fieldExtends).trans
              (verifyResponsesTranscript_extends g _ _ _ checked claim raw _ collected _ _ root columns world next responseFits accepted)
      · contradiction
  · contradiction

/-- One item in the shared helper loop, which uses the same query for
each helper root and gives each call the transcript left by the last. -/
structure HelperOpening where
  root : Digest
  claim : Row
  responses : Responses
  columns : List Column

def verifyHelperLoop (parameters : BatchParameters) (fuel : ℕ) (query : RawQuery) :
    List HelperOpening → Transcript → Program (Option Transcript)
  | [], parent => .pure (some parent)
  | item :: rest, parent =>
    bind (verifyFromParametersTranscript parameters fuel query item.claim item.responses parent item.root item.columns)
      fun result => match result with
        | none => .pure none
        | some next => verifyHelperLoop parameters fuel query rest next

/-- The helper roots, terminal values and openings use the same original
order. Shape checks make the two zips lossless. -/
def checkedHelperItems (repetitions : List ℕ) (roots : List Digest) (claims : List Row)
    (openings : List (Responses × List Column)) : Option (List HelperOpening) :=
  let count := repetitions.sum
  if roots.length = count ∧ claims.length = count ∧ openings.length = count then
    some ((roots.zip claims).zipWith (fun (root, claim) (responses, columns) =>
      ⟨root, claim, responses, columns⟩) openings)
  else none

theorem checkedHelperItems_count (repetitions : List ℕ) (roots : List Digest) (claims : List Row)
    (openings : List (Responses × List Column)) (items : List HelperOpening)
    (built : checkedHelperItems repetitions roots claims openings = some items) :
    items.length = repetitions.sum := by
  unfold checkedHelperItems at built
  dsimp only at built
  split at built
  · rename_i sizes
    have same := Option.some.inj built
    rw [← same]
    simp only [List.length_zipWith, List.length_zip, sizes.1, sizes.2.1, sizes.2.2, Nat.min_self]
  · contradiction

/-- Execute the shared helper phase after checked lookup repetitions
and normalization of the terminal helper claims. A malformed packet
count rejects before any helper opening. -/
def verifySharedHelpers (parameters : BatchParameters) (fuel : ℕ) (query : RawQuery)
    (repetitions : List ℕ) (roots : List Digest) (claims : List Row)
    (openings : List (Responses × List Column)) (parent : Transcript) : Program (Option Transcript) :=
  match checkedHelperItems repetitions roots claims openings with
  | none => .pure none
  | some items => verifyHelperLoop parameters fuel query items parent

/-- Each successful helper preserves the exact transcript extension
through the full loop, including framing and the trusted profile. -/
theorem verifyHelperLoop_extends (parameters : BatchParameters) (fuel : ℕ) (query : RawQuery)
    (items : List HelperOpening) (parent : Transcript) (world : World) (next : Transcript)
    (fits : ∀ item ∈ items, (queryBytes item.root query item.claim).length < TranscriptFrame.lengthLimit ∧
      (responsesCodec.encode item.responses).length < TranscriptFrame.lengthLimit)
    (accepted : (run (verifyHelperLoop parameters fuel query items parent) world).run.1 = some next) :
    NativeTranscriptExtension.Extends parent next := by
  induction items generalizing parent with
  | nil =>
    change some parent = some next at accepted
    cases Option.some.inj accepted
    exact NativeTranscriptExtension.Extends.refl _
  | cons item rest ih =>
    let first := verifyFromParametersTranscript parameters fuel query item.claim item.responses parent item.root item.columns
    change (run (OracleProgram.bind first fun result =>
      match result with
      | none => .pure none
      | some current => verifyHelperLoop parameters fuel query rest current) world).run.1 = some next at accepted
    rw [OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
    cases result : (run first world).run.1 with
    | none =>
      rw [result] at accepted
      change none = some next at accepted
      contradiction
    | some current =>
      rw [result] at accepted
      obtain ⟨queryFit, responseFit⟩ := fits item List.mem_cons_self
      have extended := verifyFromParametersTranscript_extends parameters fuel query item.claim item.responses
        parent item.root item.columns world current queryFit responseFit result
      exact extended.trans (ih current (fun part member => fits part (List.mem_cons_of_mem _ member)) accepted)

/-- At each original helper ordinal, successful execution supplies the
actual framed parent and the accepted single call's complete log. -/
theorem verifyHelperLoop_call (parameters : BatchParameters) (fuel : ℕ) (query : RawQuery)
    (items : List HelperOpening) (parent : Transcript) (world : World) (next : Transcript)
    (framed : NativeTranscriptFraming.Framed parent)
    (fits : ∀ item ∈ items, (queryBytes item.root query item.claim).length < TranscriptFrame.lengthLimit ∧
      (responsesCodec.encode item.responses).length < TranscriptFrame.lengthLimit)
    (accepted : (run (verifyHelperLoop parameters fuel query items parent) world).run.1 = some next)
    (ordinal : Fin items.length) :
    let item := items.get ordinal
    ∃ (before after : Transcript),
      NativeTranscriptExtension.Extends parent before ∧ NativeTranscriptFraming.Framed before ∧
      (run (verifyFromParametersTranscript parameters fuel query item.claim item.responses before
        item.root item.columns) world).run.1 = some after ∧
      (run (verifyFromParameters parameters fuel query item.claim item.responses before
        item.root item.columns) world).run.1 = true ∧
      (run (verifyFromParameters parameters fuel query item.claim item.responses before
        item.root item.columns) world).run.2.Sublist
        (run (verifyHelperLoop parameters fuel query items parent) world).run.2 := by
  induction items generalizing parent with
  | nil => exact Fin.elim0 ordinal
  | cons item rest ih =>
    let first := verifyFromParametersTranscript parameters fuel query item.claim item.responses parent item.root item.columns
    have execution :
        (run (verifyHelperLoop parameters fuel query (item :: rest) parent) world).run =
          ((run (match (run first world).run.1 with
            | none => .pure none
            | some current => verifyHelperLoop parameters fuel query rest current) world).run.1,
           (run first world).run.2 ++ (run (match (run first world).run.1 with
            | none => .pure none
            | some current => verifyHelperLoop parameters fuel query rest current) world).run.2) := by
      rw [verifyHelperLoop, OracleProgram.run_bind, ObservationReplay.run_bind]
    rw [execution] at accepted ⊢
    cases returned : (run first world).run.1 with
    | none =>
      rw [returned] at accepted
      contradiction
    | some current =>
      rw [returned] at accepted
      refine Fin.cases ?_ (fun index => ?_) ordinal
      · have original := verifyFromParametersTranscript_run parameters fuel query item.claim item.responses
          parent item.root item.columns world
        change (run (verifyFromParameters parameters fuel query item.claim item.responses parent item.root item.columns)
          world).run = ((run first world).run.1.isSome, (run first world).run.2) at original
        have checked : (run (verifyFromParameters parameters fuel query item.claim item.responses
            parent item.root item.columns) world).run.1 = true := by
          rw [original, returned]
          rfl
        have logged : (run (verifyFromParameters parameters fuel query item.claim item.responses
            parent item.root item.columns) world).run.2.Sublist
            ((run first world).run.2 ++ (run (verifyHelperLoop parameters fuel query rest current) world).run.2) := by
          rw [original]
          exact List.sublist_append_left _ _
        exact ⟨parent, current, NativeTranscriptExtension.Extends.refl _, framed, returned, checked, logged⟩
      · obtain ⟨queryFit, responseFit⟩ := fits item List.mem_cons_self
        have extended := verifyFromParametersTranscript_extends parameters fuel query item.claim item.responses
          parent item.root item.columns world current queryFit responseFit returned
        obtain ⟨before, after, later, framedBefore, result, success, logged⟩ :=
          ih current (NativeTranscriptFraming.of_extension framed extended)
            (fun found member => fits found (List.mem_cons_of_mem _ member)) accepted index
        exact ⟨before, after, extended.trans later, framedBefore, result, success,
          logged.trans (List.sublist_append_right _ _)⟩

theorem verifySharedHelpers_extends (parameters : BatchParameters) (fuel : ℕ) (query : RawQuery)
    (repetitions : List ℕ) (roots : List Digest) (claims : List Row)
    (openings : List (Responses × List Column)) (parent : Transcript) (world : World) (next : Transcript)
    (fits : ∀ items, checkedHelperItems repetitions roots claims openings = some items →
      ∀ item ∈ items, (queryBytes item.root query item.claim).length < TranscriptFrame.lengthLimit ∧
        (responsesCodec.encode item.responses).length < TranscriptFrame.lengthLimit)
    (accepted : (run (verifySharedHelpers parameters fuel query repetitions roots claims openings parent) world).run.1 =
      some next) :
    NativeTranscriptExtension.Extends parent next := by
  unfold verifySharedHelpers at accepted
  split at accepted
  · change none = some next at accepted
    contradiction
  next items decoded =>
    exact verifyHelperLoop_extends parameters fuel query items parent world next (fits items decoded) accepted

/-- The supplied root, terminal claim and proof packet at an ordinal
select the same normalized helper item. -/
theorem checkedHelperItems_at (repetitions : List ℕ) (roots : List Digest) (claims : List Row)
    (openings : List (Responses × List Column)) (items : List HelperOpening)
    (built : checkedHelperItems repetitions roots claims openings = some items)
    (index : ℕ) (root : Digest) (claim : Row) (raw : Responses) (columns : List Column)
    (atRoot : roots[index]? = some root) (atClaim : claims[index]? = some claim)
    (atOpening : openings[index]? = some (raw, columns)) :
    items[index]? = some ⟨root, claim, raw, columns⟩ := by
  unfold checkedHelperItems at built
  dsimp only at built
  split at built
  · cases Option.some.inj built
    obtain ⟨rootBound, rootEq⟩ := List.getElem?_eq_some_iff.mp atRoot
    obtain ⟨claimBound, claimEq⟩ := List.getElem?_eq_some_iff.mp atClaim
    obtain ⟨openingBound, openingEq⟩ := List.getElem?_eq_some_iff.mp atOpening
    apply List.getElem?_eq_some_iff.mpr
    refine ⟨by simp only [List.length_zipWith, List.length_zip]; omega, ?_⟩
    simp only [List.getElem_zipWith, List.getElem_zip, rootEq, claimEq, openingEq]
  · contradiction

/-- An accepted helper phase contains the successful opening for the
original ordinal, with the exact root, claim, packet and input transcript. -/
theorem verifySharedHelpers_call (parameters : BatchParameters) (fuel : ℕ) (query : RawQuery)
    (repetitions : List ℕ) (roots : List Digest) (claims : List Row)
    (openings : List (Responses × List Column)) (parent : Transcript) (world : World) (next : Transcript)
    (framed : NativeTranscriptFraming.Framed parent)
    (fits : ∀ items, checkedHelperItems repetitions roots claims openings = some items →
      ∀ item ∈ items, (queryBytes item.root query item.claim).length < TranscriptFrame.lengthLimit ∧
        (responsesCodec.encode item.responses).length < TranscriptFrame.lengthLimit)
    (accepted : (run (verifySharedHelpers parameters fuel query repetitions roots claims openings parent) world).run.1 =
      some next)
    (index : ℕ) (root : Digest) (claim : Row) (raw : Responses) (columns : List Column)
    (atRoot : roots[index]? = some root) (atClaim : claims[index]? = some claim)
    (atOpening : openings[index]? = some (raw, columns)) :
    ∃ before,
      NativeTranscriptExtension.Extends parent before ∧ NativeTranscriptFraming.Framed before ∧
      (queryBytes root query claim).length < TranscriptFrame.lengthLimit ∧
      (responsesCodec.encode raw).length < TranscriptFrame.lengthLimit ∧
      (run (verifyFromParameters parameters fuel query claim raw before root columns) world).run.1 = true ∧
      (run (verifyFromParameters parameters fuel query claim raw before root columns) world).run.2.Sublist
        (run (verifySharedHelpers parameters fuel query repetitions roots claims openings parent) world).run.2 := by
  unfold verifySharedHelpers at accepted ⊢
  cases decoded : checkedHelperItems repetitions roots claims openings with
  | none => rw [decoded] at accepted; contradiction
  | some items =>
    rw [decoded] at accepted
    have itemAt := checkedHelperItems_at repetitions roots claims openings items decoded index root claim raw
      columns atRoot atClaim atOpening
    obtain ⟨bounded, itemEq⟩ := List.getElem?_eq_some_iff.mp itemAt
    let ordinal : Fin items.length := ⟨index, bounded⟩
    have item : items.get ordinal = ⟨root, claim, raw, columns⟩ := itemEq
    obtain ⟨before, after, extended, beforeFramed, _, success, logged⟩ :=
      verifyHelperLoop_call parameters fuel query items parent world next framed (fits items decoded) accepted ordinal
    rw [item] at success logged
    obtain ⟨queryFit, responseFit⟩ := fits items decoded _ (List.mem_of_getElem? itemAt)
    exact ⟨before, extended, beforeFramed, queryFit, responseFit, success, logged⟩

/-- Recover the ordered native index draws and the column checks from a
successful single-opening response. -/
theorem verifyResponses_accepted (g : Geometry) (width coefficientBlocks left : ℕ)
    (query : List (QueryPair width)) (claim : Row) (raw : Responses)
    (randomValues : List NativeFieldRepresentation.BabyWord) (parent : Transcript)
    (count domain : NativeUsizeMessage.Usize) (root : Digest) (columns : List Column) (world : World)
    (accepted : (run (verifyResponses g width coefficientBlocks left query claim raw randomValues parent count domain root columns)
      world).run.1 = true) :
    ∃ responses draw,
      prepareResponses g.height g.columns coefficientBlocks g.blockWidth width randomValues raw.1.val
        [(structuredWeights (query.take left), raw.2.val)] = some responses ∧
      NativeIndexFirstReadLaw.values g.height (bindResponses parent raw) NativeGoldPcsColumns.label domain count world = some draw ∧
      (run (verifyDraws g width responses root draw columns) world).run.1 = true ∧
      (run (verifyDraws g width responses root draw columns) world).run.2.Sublist
        (run (verifyResponses g width coefficientBlocks left query claim raw randomValues parent count domain root columns) world).run.2 ∧
      NativeIndexRequest.check domain count = true := by
  unfold verifyResponses at accepted ⊢
  dsimp only at accepted ⊢
  split at accepted
  · contradiction
  next responses prepared =>
    let request := NativeIndexRequest.request (bindResponses parent raw) NativeGoldPcsColumns.label domain count
    rw [prepared]
    simp only [OracleProgram.run_bind, ObservationReplay.run_bind] at accepted ⊢
    cases sampled : (run request world).run.1 with
    | none =>
      rw [show (run (NativeIndexRequest.request (bindResponses parent raw) NativeGoldPcsColumns.label domain count) world).run.1 =
        none from sampled] at accepted
      contradiction
    | some sample =>
      have same : (run (NativeIndexRequest.request (bindResponses parent raw) NativeGoldPcsColumns.label domain count) world).run.1 =
          some sample := sampled
      cases decoded : NativeGoldPcsDraws.typed g.height count.val sample.draws with
      | none =>
        simp only [same, decoded] at accepted
        contradiction
      | some draw =>
        have selected : NativeIndexFirstReadLaw.values g.height (bindResponses parent raw) NativeGoldPcsColumns.label domain count world =
            some draw := by
          unfold NativeIndexFirstReadLaw.values
          change ((run request world).run.1.bind _) = some draw
          rw [sampled, Option.bind_some, decoded]
        simp only [same, decoded] at accepted
        have columnAccepted : (run (verifyDraws g width responses root draw columns) world).run.1 = true := by
          rw [OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
          change ((run (verifyDraws g width responses root draw columns) world).run.1 && claimMatches left query claim raw) =
            true at accepted
          simp only [Bool.and_eq_true] at accepted
          exact accepted.1
        refine ⟨responses, draw, rfl, selected, columnAccepted, ?_, NativeIndexRequest.accepted_check _ _ _ _ world sample sampled⟩
        simp only [decoded, OracleProgram.run_bind, ObservationReplay.run_bind]
        change (run (verifyDraws g width responses root draw columns) world).run.2.Sublist
          ((run request world).run.2 ++ ((run (verifyDraws g width responses root draw columns) world).run.2 ++ []))
        rw [List.append_nil]
        exact List.sublist_append_right _ _

/-- Acceptance checks the advertised claim against the actual structured
response suffix fold. -/
theorem verifyResponses_claim (g : Geometry) (width coefficientBlocks left : ℕ)
    (query : List (QueryPair width)) (claim : Row) (raw : Responses)
    (randomValues : List NativeFieldRepresentation.BabyWord) (parent : Transcript)
    (count domain : NativeUsizeMessage.Usize) (root : Digest) (columns : List Column) (world : World)
    (accepted : (run (verifyResponses g width coefficientBlocks left query claim raw randomValues parent count domain root columns)
      world).run.1 = true) :
    ∃ finished, finishResponse left query raw.2.val = some finished ∧
      List.ofFn finished = claim.val.map NativeFieldRepresentation.babyValue := by
  unfold verifyResponses at accepted
  dsimp only at accepted
  split at accepted
  · contradiction
  · simp only [OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
    split at accepted
    · contradiction
    · split at accepted
      · contradiction
      · simp only [OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
        have checked : claimMatches left query claim raw = true := (Bool.and_eq_true_iff.mp accepted).2
        unfold claimMatches at checked
        cases folded : finishResponse left query raw.2.val with
        | none => rw [folded] at checked; contradiction
        | some finished =>
          simp only [folded, Option.map_some, Option.getD_some, decide_eq_true_eq] at checked
          exact ⟨finished, rfl, checked⟩

end FormalProof4FHE.HasteBoots.NativeBabyBearSingleOpening
