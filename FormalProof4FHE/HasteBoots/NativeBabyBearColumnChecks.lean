module

public import FormalProof4FHE.HasteBoots.NativeBabyBearColumnAuthentication
public import FormalProof4FHE.HasteBoots.NativeColumnLayout
public import FormalProof4FHE.HasteBoots.NativeBrakedownParameters
public import FormalProof4FHE.HasteBoots.NTTBlockEncoder
public import FormalProof4FHE.HasteBoots.NativeNTTRoots
public import FormalProof4FHE.HasteBoots.BatchGrouping
public import FormalProof4FHE.HasteBoots.FlatMatrixFold
public import FormalProof4FHE.HasteBoots.NativeIndexFirstReadLaw
public import FormalProof4FHE.HasteBoots.ProgramFirstStreamRead
public import FormalProof4FHE.HasteBoots.NativeGoldBlockCodeContext
import all Init.Data.String.Defs

@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeBabyBearColumnChecks

open InputIndexedOracle (Input World)
open NativeRootMessage (Digest)
open NativeFieldRepresentation (BabyWord babyValue)
open NativeFields (BabyBear)
open NativeBrakedownParameters (Geometry)
open NativeBabyBearColumnAuthentication (Column)
open OracleProgram (Program run)
local instance : DecidableEq Digest := NativeGoldColumnAuthentication.digestDecidableEq

/-- The structured groups pair trusted weights with encoded responses. A
single opening supplies one group, while a batch supplies one per representative. -/
structure Responses where
  random : List BabyWord
  test : List BabyWord
  groups : List (List BabyWord × List BabyWord)

def view (words : List BabyWord) (index : ℕ) : BabyBear :=
  (words[index]?.map babyValue).getD 0

abbrev QueryPair (width : ℕ) := Bool → Fin (width * width) → BabyWord

def queryPairValue {width : ℕ} (pair : QueryPair width) :
    MatrixFold.Pair (F := BabyBear) (Lane := Fin width) :=
  fun bit lane source => babyValue (pair bit (finProdFinEquiv (lane, source)))

theorem queryPairValue_injective (width : ℕ) : Function.Injective (queryPairValue (width := width)) := by
  intro left right same
  funext bit address
  obtain ⟨⟨lane, source⟩, rfl⟩ := finProdFinEquiv.surjective address
  exact NativeFieldRepresentation.babyValue_injective
    (congrArg (fun pair => pair bit lane source) same)

def queryPrefixKeys {width : ℕ} (leftVars : ℕ) (queries : List (List (QueryPair width))) :
    List (List (QueryPair width)) :=
  queries.map (fun query => query.take leftVars)

theorem query_group_eq_iff {width : ℕ} (leftVars : ℕ) (queries : List (List (QueryPair width)))
    (first second : Fin (queryPrefixKeys leftVars queries).length) :
    BatchGrouping.groupOf (queryPrefixKeys leftVars queries) first =
        BatchGrouping.groupOf (queryPrefixKeys leftVars queries) second ↔
      ((queryPrefixKeys leftVars queries).get first).map queryPairValue =
        ((queryPrefixKeys leftVars queries).get second).map queryPairValue := by
  rw [BatchGrouping.groupOf_eq_iff]
  exact (List.map_injective_iff.mpr (queryPairValue_injective width)).eq_iff.symm

/-- Flatten the ordered tensor weights by output lane, Boolean cell, and
source lane, as in the verifier's structured response test. -/
def structuredWeights {width : ℕ} (leftQuery : List (QueryPair width)) : List BabyWord :=
  let query := leftQuery.map queryPairValue
  List.ofFn fun address : Fin (width * (2 ^ query.length * width)) =>
    let (lane, row) := finProdFinEquiv.symm address
    let (cell, source) := finProdFinEquiv.symm row
    NativeFieldRepresentation.babyOfValue (FlatMatrixFold.weights query cell lane source)

theorem structuredWeights_length {width : ℕ} (leftQuery : List (QueryPair width)) :
    (structuredWeights leftQuery).length = width * (2 ^ leftQuery.length * width) := by
  simp only [structuredWeights, List.length_ofFn, List.length_map]

theorem structuredWeights_at {width : ℕ} (leftQuery : List (QueryPair width))
    (lane source : Fin width) (cell : Fin (2 ^ (leftQuery.map queryPairValue).length)) :
    view (structuredWeights leftQuery)
      (lane.val * (2 ^ (leftQuery.map queryPairValue).length * width) + cell.val * width + source.val) =
      FlatMatrixFold.weights (leftQuery.map queryPairValue) cell lane source := by
  let row := finProdFinEquiv (cell, source)
  let address := finProdFinEquiv (lane, row)
  have indexed : address.val =
      lane.val * (2 ^ (leftQuery.map queryPairValue).length * width) + cell.val * width + source.val := by
    simp only [address, row, RowLayout.address, Nat.add_assoc]
  rw [← indexed]
  let values := fun index : Fin (width * (2 ^ (leftQuery.map queryPairValue).length * width)) =>
    let (a, r) := finProdFinEquiv.symm index
    let (c, d) := finProdFinEquiv.symm r
    NativeFieldRepresentation.babyOfValue (FlatMatrixFold.weights (leftQuery.map queryPairValue) c a d)
  change view (List.ofFn values) address.val = _
  have inside : address.val < (List.ofFn values).length := by
    simpa only [List.length_ofFn] using address.isLt
  simp only [view, List.getElem?_eq_getElem inside, Option.map_some, Option.getD_some,
    List.getElem_ofFn, Fin.eta, values, address, row, Equiv.symm_apply_apply,
    NativeFieldRepresentation.babyValue_ofValue]

/-- Grouping is derived solely from the trusted query prefixes. The proof
supplies exactly one raw response for each first-seen prefix. -/
def prepareGroups {width : ℕ} (leftVars : ℕ) (queries : List (List (QueryPair width)))
    (responses : List (List BabyWord)) : Option (List ℕ × List (List BabyWord × List BabyWord)) :=
  let partition := BatchGrouping.compute (queryPrefixKeys leftVars queries)
  if queries.all (fun query => leftVars ≤ query.length) && responses.length = partition.1.length then
    some (partition.2, (partition.1.map structuredWeights).zip responses)
  else none

theorem prepareGroups_spec {width : ℕ} (leftVars : ℕ) (queries : List (List (QueryPair width)))
    (responses : List (List BabyWord)) (assignments : List ℕ) (groups : List (List BabyWord × List BabyWord))
    (computed : prepareGroups leftVars queries responses = some (assignments, groups)) :
    let partition := BatchGrouping.compute (queryPrefixKeys leftVars queries)
    assignments = partition.2 ∧ responses.length = partition.1.length ∧
      groups = (partition.1.map structuredWeights).zip responses := by
  dsimp only [prepareGroups] at computed ⊢
  split at computed
  · rename_i valid
    simp only [Bool.and_eq_true, decide_eq_true_eq] at valid
    obtain ⟨sameAssignments, sameGroups⟩ := Prod.mk.inj (Option.some.inj computed)
    exact ⟨sameAssignments.symm, valid.2, sameGroups.symm⟩
  · contradiction

/-- Each response lane is sliced before padding. This prevents an incomplete
coefficient block from reading the next lane's response. -/
def responseCoefficients (message coefficientBlocks block : ℕ) (words : List BabyWord)
    (lane : ℕ) : Fin coefficientBlocks → Fin block → BabyBear :=
  RowLayout.padded (fun offset : Fin message => view words (lane * message + offset.val))

def encodeResponses (logSize message coefficientBlocks block width : ℕ)
    (words : List BabyWord) : List BabyWord :=
  List.ofFn fun address : Fin (width * (2 ^ logSize * block)) =>
    let (lane, cell) := finProdFinEquiv.symm address
    let (position, coordinate) := finProdFinEquiv.symm cell
    NativeFieldRepresentation.babyOfValue
      (NTTBlockEncoder.encode (NativeNTTRoots.babyBearRoot logSize)
        (responseCoefficients message coefficientBlocks block words lane.val) position coordinate)

theorem encodeResponses_length (logSize message coefficientBlocks block width : ℕ) (words : List BabyWord) :
    (encodeResponses logSize message coefficientBlocks block width words).length =
      width * (2 ^ logSize * block) := List.length_ofFn

theorem encodeResponses_at (logSize message coefficientBlocks block width : ℕ)
    (words : List BabyWord) (lane : Fin width) (position : Fin (2 ^ logSize)) (coordinate : Fin block) :
    view (encodeResponses logSize message coefficientBlocks block width words)
      (lane.val * (2 ^ logSize * block) + position.val * block + coordinate.val) =
      NTTBlockEncoder.encode (NativeNTTRoots.babyBearRoot logSize)
        (responseCoefficients message coefficientBlocks block words lane.val) position coordinate := by
  rw [← NativeColumnLayout.response_address lane position coordinate]
  let address := NativeColumnLayout.responseAddress lane position coordinate
  change view _ address.val = _
  have inside : address.val < (encodeResponses logSize message coefficientBlocks block width words).length := by
    rw [encodeResponses_length]
    exact address.isLt
  simp only [view, List.getElem?_eq_getElem inside, Option.map_some, Option.getD_some]
  unfold encodeResponses
  simp only [List.getElem_ofFn, Fin.eta, address, NativeColumnLayout.responseAddress, Equiv.symm_apply_apply,
    NativeFieldRepresentation.babyValue_ofValue]

theorem encodeResponses_lane_mem_code (logSize message coefficientBlocks block width : ℕ)
    [NeZero block] (supported : logSize ≤ 26) (enough : coefficientBlocks ≤ 2 ^ logSize)
    (words : List BabyWord) (lane : Fin width) :
    (fun (position : Fin (2 ^ logSize)) (coordinate : Fin block) =>
      view (encodeResponses logSize message coefficientBlocks block width words)
        (lane.val * (2 ^ logSize * block) + position.val * block + coordinate.val)) ∈
      BlockCode.code (NTTButterfly.domain logSize (NativeNTTRoots.babyBearRoot logSize)
        (NativeNTTRoots.babyBearRoot_primitive logSize supported)) coefficientBlocks block := by
  simp only [encodeResponses_at]
  exact NTTBlockEncoder.encode_mem_code _ (NativeNTTRoots.babyBearRoot_primitive _ supported)
    enough (responseCoefficients message coefficientBlocks block words lane.val)

/-- Reject malformed raw lane lengths before encoding, as the native
matrix-weighted verifier does before its per-column workers. -/
def prepareResponses (logSize message coefficientBlocks block width : ℕ)
    (random test : List BabyWord) (groups : List (List BabyWord × List BabyWord)) : Option Responses :=
  if logSize ≤ 26 && coefficientBlocks ≤ 2 ^ logSize && message ≤ coefficientBlocks * block &&
      test.length = width * message &&
      groups.all (fun group => group.2.length = width * message) then
    let encode := encodeResponses logSize message coefficientBlocks block width
    some ⟨random, encode test, groups.map fun (weights, values) => (weights, encode values)⟩
  else none

theorem prepareResponses_spec (logSize message coefficientBlocks block width : ℕ)
    (random test : List BabyWord) (groups : List (List BabyWord × List BabyWord)) (result : Responses)
    (computed : prepareResponses logSize message coefficientBlocks block width random test groups = some result) :
    logSize ≤ 26 ∧ coefficientBlocks ≤ 2 ^ logSize ∧ message ≤ coefficientBlocks * block ∧
      test.length = width * message ∧ (∀ group ∈ groups, group.2.length = width * message) ∧
      result = ⟨random, encodeResponses logSize message coefficientBlocks block width test,
        groups.map fun (weights, values) =>
          (weights, encodeResponses logSize message coefficientBlocks block width values)⟩ := by
  unfold prepareResponses at computed
  split at computed
  · rename_i ready
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ready
    obtain ⟨⟨⟨⟨supported, enough⟩, capacity⟩, testLength⟩, groupLengths⟩ := ready
    exact ⟨supported, enough, capacity, testLength, groupLengths, (Option.some.inj computed).symm⟩
  · contradiction

def dot (rows block : ℕ) (weights values : List BabyWord) (lane coordinate : ℕ) : BabyBear :=
  (List.ofFn (fun row : Fin rows =>
    view weights (lane * rows + row.val) * view values (row.val * block + coordinate))).foldl (· + ·) 0

theorem dot_layout (width rows block : ℕ) (weights values : List BabyWord)
    (lane : Fin width) (coordinate : Fin block) :
    dot rows block weights values lane.val coordinate.val =
      NativeColumnLayout.dot (fun i : Fin (width * rows) => view weights i.val)
        (fun i : Fin (rows * block) => view values i.val) lane coordinate := by
  simp only [dot, NativeColumnLayout.dot, NativeColumnLayout.weight_address, NativeColumnLayout.payload_address]

def shape (g : Geometry) (width index : ℕ) (responses : Responses) (values : List BabyWord) : Bool :=
  decide (g.stride = g.blocks * g.blockWidth ∧ index < g.blocks ∧
    values.length = g.rows * g.blockWidth ∧ responses.random.length = width * g.rows ∧
    responses.test.length = width * g.stride) &&
    responses.groups.all (fun (weights, encoded) =>
      decide (weights.length = width * g.rows ∧ encoded.length = width * g.stride))

def check (g : Geometry) (width index : ℕ) (responses : Responses) (values : List BabyWord) : Bool :=
  shape g width index responses values &&
    (List.range width).all (fun lane => (List.range g.blockWidth).all (fun coordinate =>
      let atIndex := lane * g.stride + index * g.blockWidth + coordinate
      decide (dot g.rows g.blockWidth responses.random values lane coordinate = view responses.test atIndex) &&
        responses.groups.all (fun (weights, encoded) =>
          decide (dot g.rows g.blockWidth weights values lane coordinate = view encoded atIndex))))

theorem check_iff (g : Geometry) (width index : ℕ) (responses : Responses) (values : List BabyWord) :
    check g width index responses values = true ↔
      shape g width index responses values = true ∧
      ∀ lane < width, ∀ coordinate < g.blockWidth,
        let atIndex := lane * g.stride + index * g.blockWidth + coordinate
        dot g.rows g.blockWidth responses.random values lane coordinate = view responses.test atIndex ∧
          ∀ group ∈ responses.groups,
            dot g.rows g.blockWidth group.1 values lane coordinate = view group.2 atIndex := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq]

def verify (g : Geometry) (width index : ℕ) (responses : Responses)
    (root : Digest) (column : Column) : Program Bool :=
  OracleProgram.bind (NativeBabyBearColumnAuthentication.verify g.height index root column) fun authenticated =>
    .pure (authenticated && check g width index responses column.values.val)

def verifyRaw (g : Geometry) (coefficientBlocks width index : ℕ)
    (random test : List BabyWord) (groups : List (List BabyWord × List BabyWord))
    (root : Digest) (column : Column) : Program Bool :=
  if g.blocks = 2 ^ g.height then
    match prepareResponses g.height g.columns coefficientBlocks g.blockWidth width random test groups with
    | none => .pure false
    | some responses => verify g width index responses root column
  else .pure false

theorem verifyRaw_prepared (g : Geometry) (coefficientBlocks width index : ℕ)
    (random test : List BabyWord) (groups : List (List BabyWord × List BabyWord))
    (root : Digest) (column : Column) (world : World)
    (accepted : (run (verifyRaw g coefficientBlocks width index random test groups root column) world).run.1 = true) :
    g.blocks = 2 ^ g.height ∧
    ∃ responses, prepareResponses g.height g.columns coefficientBlocks g.blockWidth width random test groups = some responses ∧
      verifyRaw g coefficientBlocks width index random test groups root column = verify g width index responses root column := by
  unfold verifyRaw at accepted
  split at accepted
  · rename_i blocks
    cases prepared : prepareResponses g.height g.columns coefficientBlocks g.blockWidth width random test groups with
    | none =>
      simp only [prepared, run, CanonicalTranscriptSampler.run_pure] at accepted
      contradiction
    | some responses =>
      exact ⟨blocks, responses, rfl, by simp only [verifyRaw, blocks, ite_true, prepared]⟩
  · change false = true at accepted
    contradiction

def verifyQueries (g : Geometry) (coefficientBlocks leftVars index : ℕ) {width : ℕ}
    (queries : List (List (QueryPair width))) (random test : List BabyWord)
    (responses : List (List BabyWord)) (root : Digest) (column : Column) : Program Bool :=
  match prepareGroups leftVars queries responses with
  | none => .pure false
  | some (_, groups) => verifyRaw g coefficientBlocks width index random test groups root column

theorem verifyQueries_prepared (g : Geometry) (coefficientBlocks leftVars index : ℕ) {width : ℕ}
    (queries : List (List (QueryPair width))) (random test : List BabyWord)
    (responses : List (List BabyWord)) (root : Digest) (column : Column) (world : World)
    (accepted : (run (verifyQueries g coefficientBlocks leftVars index queries random test responses root column) world).run.1 = true) :
    ∃ assignments groups, prepareGroups leftVars queries responses = some (assignments, groups) ∧
      verifyQueries g coefficientBlocks leftVars index queries random test responses root column =
        verifyRaw g coefficientBlocks width index random test groups root column := by
  cases prepared : prepareGroups leftVars queries responses with
  | none =>
    simp only [verifyQueries, prepared, run, CanonicalTranscriptSampler.run_pure] at accepted
    contradiction
  | some pair =>
    obtain ⟨assignments, groups⟩ := pair
    exact ⟨assignments, groups, rfl, by simp only [verifyQueries, prepared]⟩

def verifyColumns (g : Geometry) (width : ℕ) (responses : Responses) (root : Digest) :
    List (Fin (2 ^ g.height) × Column) → Program Bool
  | [] => .pure true
  | (position, column) :: rest =>
    OracleProgram.bind (verify g width position.val responses root column) fun accepted =>
      if accepted then verifyColumns g width responses root rest else .pure false

theorem verifyColumns_member (g : Geometry) (width : ℕ) (responses : Responses) (root : Digest)
    (world : World) (jobs : List (Fin (2 ^ g.height) × Column))
    (accepted : (run (verifyColumns g width responses root jobs) world).run.1 = true) :
    ∀ job ∈ jobs,
      (run (verify g width job.1.val responses root job.2) world).run.1 = true ∧
      (run (verify g width job.1.val responses root job.2) world).run.2.Sublist
        (run (verifyColumns g width responses root jobs) world).run.2 := by
  induction jobs with
  | nil => simp
  | cons head rest ih =>
    let packet := (run (verify g width head.1.val responses root head.2) world).run
    have headAccepted : packet.1 = true := by
      cases tested : packet.1
      · simp only [verifyColumns, OracleProgram.run_bind, ObservationReplay.run_bind,
          ← show packet.1 = (run (verify g width head.1.val responses root head.2) world).run.1 from rfl,
          tested, Bool.false_eq_true, ite_false, run, CanonicalTranscriptSampler.run_pure] at accepted
      · rfl
    have full : (run (verifyColumns g width responses root (head :: rest)) world).run =
        let tail := (run (verifyColumns g width responses root rest) world).run
        (tail.1, packet.2 ++ tail.2) := by
      simp only [verifyColumns, OracleProgram.run_bind, ObservationReplay.run_bind,
        ← show packet.1 = (run (verify g width head.1.val responses root head.2) world).run.1 from rfl,
        headAccepted, ite_true]
      rfl
    rw [full] at accepted
    intro job member
    rw [full]
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨headAccepted, List.sublist_append_left _ _⟩
    · obtain ⟨ok, logged⟩ := ih accepted job later
      exact ⟨ok, logged.trans (List.sublist_append_right _ _)⟩

/-- One proof column per sorted distinct index. A mismatch rejects before
running any column verifier. -/
def verifyDraws (g : Geometry) (width : ℕ) (responses : Responses) (root : Digest)
    {count : ℕ} (draw : Fin count → Fin (2 ^ g.height)) (columns : List Column) : Program Bool :=
  let indices := NativeColumnLayout.distinctIndices draw
  if columns ≠ [] ∧ indices.length = columns.length then
    verifyColumns g width responses root (indices.zip columns)
  else .pure false

theorem verifyDraws_covers (g : Geometry) (width : ℕ) (responses : Responses) (root : Digest)
    {count : ℕ} (draw : Fin count → Fin (2 ^ g.height)) (columns : List Column) (world : World)
    (accepted : (run (verifyDraws g width responses root draw columns) world).run.1 = true) :
    ∀ i, ∃ column ∈ columns,
      (run (verify g width (draw i).val responses root column) world).run.1 = true ∧
      (run (verify g width (draw i).val responses root column) world).run.2.Sublist
        (run (verifyDraws g width responses root draw columns) world).run.2 := by
  let indices := NativeColumnLayout.distinctIndices draw
  by_cases shape : columns ≠ [] ∧ indices.length = columns.length
  · have program : verifyDraws g width responses root draw columns =
        verifyColumns g width responses root (indices.zip columns) := by
      unfold verifyDraws
      exact ite_eq_left shape
    rw [program] at accepted ⊢
    intro i
    have member : draw i ∈ (indices.zip columns).map Prod.fst := by
      rw [List.map_fst_zip shape.2.le]
      exact NativeColumnLayout.mem_distinctIndices draw i
    obtain ⟨⟨position, column⟩, paired, atDraw⟩ := List.mem_map.mp member
    change position = draw i at atDraw
    subst position
    refine ⟨column, ?_, verifyColumns_member g width responses root world _ accepted (draw i, column) paired⟩
    have source : column ∈ (indices.zip columns).map Prod.snd := List.mem_map.mpr ⟨(draw i, column), paired, rfl⟩
    rw [List.map_snd_zip shape.2.ge] at source
    exact source
  · simp only [verifyDraws, ← show indices = NativeColumnLayout.distinctIndices draw from rfl,
      ite_eq_right shape, run, CanonicalTranscriptSampler.run_pure] at accepted
    contradiction

abbrev RawBatchResponses :=
  NativeBabyBearColumnAuthentication.Row × NativePrefixCodec.Vector NativeBabyBearColumnAuthentication.Row

def batchResponsesCodec : NativePrefixCodec.Codec RawBatchResponses :=
  NativePrefixCodec.product NativeBabyBearColumnAuthentication.rowCodec
    (NativePrefixCodec.vector NativeBabyBearColumnAuthentication.rowCodec)

def bindBatchResponses (parent : NativeTranscript.Transcript)
    (raw : RawBatchResponses) : NativeTranscript.Transcript :=
  NativeTranscript.appendBytes parent (NativeTranscript.utf8 "mw batch linear responses")
    (batchResponsesCodec.encode raw)

theorem bindBatchResponses_injective (parent : NativeTranscript.Transcript) (left right : RawBatchResponses)
    (leftFits : (batchResponsesCodec.encode left).length < TranscriptFrame.lengthLimit)
    (rightFits : (batchResponsesCodec.encode right).length < TranscriptFrame.lengthLimit)
    (same : (bindBatchResponses parent left).input = (bindBatchResponses parent right).input) :
    left = right := by
  let label := NativeTranscript.utf8 "mw batch linear responses"
  let first : TranscriptFrame.Frame := ⟨1, label, batchResponsesCodec.encode left⟩
  let second : TranscriptFrame.Frame := ⟨1, label, batchResponsesCodec.encode right⟩
  change parent.input ++ TranscriptFrame.encode first = parent.input ++ TranscriptFrame.encode second at same
  have labelFits : label.length < TranscriptFrame.lengthLimit := by decide +kernel
  have frames := TranscriptFrame.encode_injective first second ⟨labelFits, leftFits⟩
    ⟨labelFits, rightFits⟩ (List.append_cancel_left same)
  exact batchResponsesCodec.encode_injective (congrArg TranscriptFrame.Frame.message frames)

/-- Commit the raw response tuple before making the native ordered index
request. The same tuple supplies the later encoded response checks. -/
def verifyBatch (g : Geometry) (coefficientBlocks leftVars : ℕ) {width : ℕ}
    (queries : List (List (QueryPair width))) (random : List BabyWord) (raw : RawBatchResponses)
    (parent : NativeTranscript.Transcript) (domain count : NativeUsizeMessage.Usize)
    (root : Digest) (columns : List Column) : Program Bool :=
  if g.blocks ≠ 2 ^ g.height ∨ domain.val ≠ g.blocks then .pure false
  else match prepareGroups leftVars queries (raw.2.val.map Subtype.val) with
    | none => .pure false
    | some (_, groups) =>
      match prepareResponses g.height g.columns coefficientBlocks g.blockWidth width random raw.1.val groups with
      | none => .pure false
      | some responses =>
        OracleProgram.bind (NativeIndexRequest.request (bindBatchResponses parent raw) NativeGoldPcsColumns.label domain count)
          (fun sampled => match sampled with
            | none => .pure false
            | some sample => match NativeGoldPcsDraws.typed g.height count.val sample.draws with
              | none => .pure false
              | some draw => verifyDraws g width responses root draw columns)

theorem verifyBatch_accepted {width : ℕ} (g : Geometry) (coefficientBlocks leftVars : ℕ)
    (queries : List (List (QueryPair width))) (random : List BabyWord) (raw : RawBatchResponses)
    (parent : NativeTranscript.Transcript) (domain count : NativeUsizeMessage.Usize)
    (root : Digest) (columns : List Column) (world : World)
    (accepted : (run (verifyBatch g coefficientBlocks leftVars queries random raw parent domain count root columns) world).run.1 = true) :
    ∃ assignments groups responses draw,
      prepareGroups leftVars queries (raw.2.val.map Subtype.val) = some (assignments, groups) ∧
      prepareResponses g.height g.columns coefficientBlocks g.blockWidth width random raw.1.val groups = some responses ∧
      NativeIndexFirstReadLaw.values g.height (bindBatchResponses parent raw)
        NativeGoldPcsColumns.label domain count world = some draw ∧
      (run (verifyDraws g width responses root draw columns) world).run.1 = true ∧
      (run (verifyDraws g width responses root draw columns) world).run.2.Sublist
        (run (verifyBatch g coefficientBlocks leftVars queries random raw parent domain count root columns) world).run.2 ∧
      NativeIndexRequest.check domain count = true ∧
      (run (NativeIndexRequest.request (bindBatchResponses parent raw) NativeGoldPcsColumns.label domain count) world).run.2.IsPrefix
        (run (verifyBatch g coefficientBlocks leftVars queries random raw parent domain count root columns) world).run.2 := by
  by_cases bad : g.blocks ≠ 2 ^ g.height ∨ domain.val ≠ g.blocks
  · simp only [verifyBatch, ite_eq_left bad, run, CanonicalTranscriptSampler.run_pure, Bool.false_eq_true] at accepted
  cases grouped : prepareGroups leftVars queries (raw.2.val.map Subtype.val) with
  | none => simp only [verifyBatch, ite_eq_right bad, grouped, run, CanonicalTranscriptSampler.run_pure, Bool.false_eq_true] at accepted
  | some pair =>
    obtain ⟨assignments, groups⟩ := pair
    cases prepared : prepareResponses g.height g.columns coefficientBlocks g.blockWidth width random raw.1.val groups with
    | none =>
      simp only [verifyBatch, ite_eq_right bad, grouped, prepared, run, CanonicalTranscriptSampler.run_pure, Bool.false_eq_true] at accepted
    | some responses =>
      let request := NativeIndexRequest.request (bindBatchResponses parent raw) NativeGoldPcsColumns.label domain count
      simp only [verifyBatch, ite_eq_right bad, grouped, prepared, OracleProgram.run_bind, ObservationReplay.run_bind] at accepted ⊢
      change (run (match (run request world).run.1 with
        | none => .pure false
        | some sample => match NativeGoldPcsDraws.typed g.height count.val sample.draws with
          | none => .pure false
          | some draw => verifyDraws g width responses root draw columns) world).run.1 = true at accepted
      cases sampled : (run request world).run.1 with
      | none => simp only [sampled, run, CanonicalTranscriptSampler.run_pure, Bool.false_eq_true] at accepted
      | some sample =>
        cases decoded : NativeGoldPcsDraws.typed g.height count.val sample.draws with
        | none => simp only [sampled, decoded, run, CanonicalTranscriptSampler.run_pure, Bool.false_eq_true] at accepted
        | some draw =>
          have selected : NativeIndexFirstReadLaw.values g.height (bindBatchResponses parent raw)
              NativeGoldPcsColumns.label domain count world = some draw := by
            unfold NativeIndexFirstReadLaw.values
            change ((run request world).run.1.bind _) = some draw
            rw [sampled, Option.bind_some, decoded]
          refine ⟨assignments, groups, responses, draw, rfl, prepared, selected, ?_, ?_, ?_, ?_⟩
          · simpa only [sampled, decoded] using accepted
          · simp only [← show request = NativeIndexRequest.request (bindBatchResponses parent raw)
              NativeGoldPcsColumns.label domain count from rfl, decoded]
            exact List.sublist_append_right _ _
          · exact NativeIndexRequest.accepted_check _ _ _ _ world sample sampled
          · simp only [decoded]
            exact ⟨_, rfl⟩

/-- An accepted batch exposes the earliest positive read of its exact
bound index key, including prior reads in the enclosing attacker program. -/
theorem index_first_read_of_accepted {A : Type} {width : ℕ} (g : Geometry)
    (coefficientBlocks leftVars : ℕ) (queries : List (List (QueryPair width)))
    (random : List BabyWord) (raw : RawBatchResponses) (parent : NativeTranscript.Transcript)
    (domain count : NativeUsizeMessage.Usize) (root : Digest) (columns : List Column)
    (program : Program A) (world : World) (positive : 0 < count.val)
    (accepted : (run (verifyBatch g coefficientBlocks leftVars queries random raw parent domain count root columns) world).run.1 = true)
    (included : (run (verifyBatch g coefficientBlocks leftVars queries random raw parent domain count root columns) world).run.2.Sublist
      (run program world).run.2) :
    Nonempty (ProgramFirstStreamRead.First program world
      (NativePrequeryIndexLaw.requestInput (bindBatchResponses parent raw) NativeGoldPcsColumns.label domain count)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, valid, begins⟩ := verifyBatch_accepted g coefficientBlocks leftVars
    queries random raw parent domain count root columns world accepted
  let key := NativePrequeryIndexLaw.requestInput (bindBatchResponses parent raw) NativeGoldPcsColumns.label domain count
  let bytes := List.ofFn (InputIndexedOracle.block world key 0 (count.val * 8))
  have occurred : NativeTranscript.Observation.output key 0 bytes ∈
      (run (NativeIndexRequest.request (bindBatchResponses parent raw) NativeGoldPcsColumns.label domain count) world).run.2 := by
    rw [NativePrequeryIndexLaw.request_run _ _ _ _ _ valid]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  have nonempty : bytes ≠ [] := by
    intro empty
    have size : bytes.length = count.val * 8 := List.length_ofFn
    rw [empty, List.length_nil] at size
    omega
  exact ProgramFirstStreamRead.of_output program world key 0 bytes nonempty
    (included.subset (begins.sublist.subset occurred))

abbrev RawMatrix :=
  NativeUsizeMessage.Usize × NativeBabyBearColumnAuthentication.Row
abbrev RawQuery := NativePrefixCodec.Vector (RawMatrix × RawMatrix)
abbrev BatchQueries := NativePrefixCodec.Vector RawQuery
abbrev BatchClaims := NativePrefixCodec.Vector NativeBabyBearColumnAuthentication.Row

def rawMatrixCodec : NativePrefixCodec.Codec RawMatrix :=
  NativePrefixCodec.product NativePrefixCodec.usize NativeBabyBearColumnAuthentication.rowCodec

def batchQueriesCodec : NativePrefixCodec.Codec BatchQueries :=
  NativePrefixCodec.vector (NativePrefixCodec.vector
    (NativePrefixCodec.product rawMatrixCodec rawMatrixCodec))

def batchClaimsCodec : NativePrefixCodec.Codec BatchClaims :=
  NativePrefixCodec.vector NativeBabyBearColumnAuthentication.rowCodec

def bindBatchQueries (parent : NativeTranscript.Transcript) (context root : Digest)
    (queries : BatchQueries) (claims : BatchClaims) : NativeTranscript.Transcript :=
  NativeTranscript.appendBytes parent (NativeTranscript.utf8 "mw batched row-code v1")
    (List.ofFn context ++ List.ofFn root ++ batchQueriesCodec.encode queries ++ batchClaimsCodec.encode claims)

def interpretMatrix (width : ℕ) (raw : RawMatrix) : Option (Fin (width * width) → BabyWord) :=
  if raw.1.val = width then
    if length : raw.2.val.length = width * width then
      some (fun i => raw.2.val[i.val]'(by rw [length]; exact i.isLt))
    else none
  else none

def interpretPair (width : ℕ) (raw : RawMatrix × RawMatrix) : Option (QueryPair width) := do
  let zero ← interpretMatrix width raw.1
  let one ← interpretMatrix width raw.2
  pure (fun bit => if bit then one else zero)

def interpretBatch (width numVars : ℕ) (queries : BatchQueries) (claims : BatchClaims) :
    Option (List (List (QueryPair width))) :=
  if width = 0 || queries.val.isEmpty || queries.val.length ≠ claims.val.length ||
      !(claims.val.all (fun claim => claim.val.length = width)) then none
  else queries.val.mapM fun query =>
    if query.val.length = numVars then query.val.mapM (interpretPair width) else none

def batchRandom (g : Geometry) (fuel : ℕ) (parent : NativeTranscript.Transcript) :
    Program NativeFieldVector.Status :=
  NativePrimeRequest.request NativeFields.babyBearModulus fuel parent .vector
    (NativeTranscript.utf8 "mw batch random linear test") g.randomCount

/-- The checked raw queries are the ones bound before the native random
request. This column stage takes the trusted code-context digest as input. -/
def verifyBoundBatch (g : Geometry) (width numVars coefficientBlocks leftVars fuel : ℕ)
    (queries : BatchQueries) (claims : BatchClaims) (raw : RawBatchResponses)
    (parent : NativeTranscript.Transcript) (context root : Digest)
    (domain count : NativeUsizeMessage.Usize) (columns : List Column) : Program Bool :=
  if leftVars > numVars ∨ g.randomCount.val ≠ width * g.rows then .pure false
  else match interpretBatch width numVars queries claims with
    | none => .pure false
    | some checked =>
      let bound := bindBatchQueries parent context root queries claims
      OracleProgram.bind (batchRandom g fuel bound) fun status =>
        match status with
        | .suspended _ => .pure false
        | .finished state next =>
          let random := state.values.map fun (value : ℕ) =>
            NativeFieldRepresentation.babyOfValue (value : BabyBear)
          verifyBatch g coefficientBlocks leftVars checked random raw next domain count root columns

theorem verifyBoundBatch_origin (g : Geometry) (width numVars coefficientBlocks leftVars fuel : ℕ)
    (queries : BatchQueries) (claims : BatchClaims) (raw : RawBatchResponses)
    (parent : NativeTranscript.Transcript) (context root : Digest)
    (domain count : NativeUsizeMessage.Usize) (columns : List Column) (world : World)
    (accepted : (run (verifyBoundBatch g width numVars coefficientBlocks leftVars fuel
      queries claims raw parent context root domain count columns) world).run.1 = true) :
    let bound := bindBatchQueries parent context root queries claims
    ∃ checked state next,
      interpretBatch width numVars queries claims = some checked ∧
      (run (batchRandom g fuel bound) world).run.1 = .finished state next ∧
      state.values.length = width * g.rows ∧
      (run (verifyBatch g coefficientBlocks leftVars checked
        (state.values.map fun (value : ℕ) => NativeFieldRepresentation.babyOfValue (value : BabyBear))
        raw next domain count root columns) world).run.1 = true := by
  let bound := bindBatchQueries parent context root queries claims
  by_cases bad : leftVars > numVars ∨ g.randomCount.val ≠ width * g.rows
  · simp only [verifyBoundBatch, ite_eq_left bad, run, CanonicalTranscriptSampler.run_pure, Bool.false_eq_true] at accepted
  cases interpreted : interpretBatch width numVars queries claims with
  | none =>
    simp only [verifyBoundBatch, ite_eq_right bad, interpreted, run, CanonicalTranscriptSampler.run_pure,
      Bool.false_eq_true] at accepted
  | some checked =>
    simp only [verifyBoundBatch, ite_eq_right bad, interpreted, OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
    cases sampled : (run (batchRandom g fuel bound) world).run.1 with
    | suspended state =>
      simp only [← show bound = bindBatchQueries parent context root queries claims from rfl, sampled,
        run, CanonicalTranscriptSampler.run_pure, Bool.false_eq_true] at accepted
    | finished state next =>
      have length := NativePrimeRequest.finished_length NativeFields.babyBearModulus fuel bound .vector
        (NativeTranscript.utf8 "mw batch random linear test") g.randomCount world state next sampled
      have countEq : g.randomCount.val = width * g.rows := by
        by_contra different
        exact bad (Or.inr different)
      refine ⟨checked, state, next, rfl, sampled, length.trans countEq, ?_⟩
      simpa only [← show bound = bindBatchQueries parent context root queries claims from rfl, sampled] using accepted

/-- Finish a lane-major response with the original query's suffix in
the native Boolean-cell order. -/
def finishResponse {width : ℕ} (leftVars : ℕ) (query : List (QueryPair width))
    (response : List BabyWord) : Option (Fin width → BabyBear) :=
  let suffix := (query.drop leftVars).map queryPairValue
  if response.length = width * 2 ^ suffix.length then
    some (FlatMatrixFold.foldAll suffix (fun cell lane =>
      view response (lane.val * 2 ^ suffix.length + cell.val)))
  else none

theorem finishResponse_eq_weighted {width : ℕ} (leftVars : ℕ) (query : List (QueryPair width))
    (response : List BabyWord) (finished : Fin width → BabyBear)
    (computed : finishResponse leftVars query response = some finished) :
    let suffix := (query.drop leftVars).map queryPairValue
    finished = MatrixResponse.finishMessage (FlatMatrixFold.weights suffix)
      (fun lane cell => view response (lane.val * 2 ^ suffix.length + cell.val)) := by
  dsimp only [finishResponse] at computed ⊢
  split at computed
  · rw [FlatMatrixFold.finishMessage_eq_fold]
    exact (Option.some.inj computed).symm
  · contradiction

noncomputable def finishEncodedResponse {width size coefficientBlocks block logSize : ℕ}
    (domain : Fin (2 ^ logSize) → BabyBear) (capacity : size ≤ coefficientBlocks * block)
    (right : Fin size → Matrix (Fin width) (Fin width) BabyBear)
    (encoded : Fin width → Fin (2 ^ logSize) → Fin block → BabyBear) : Fin width → BabyBear :=
  MatrixResponse.finishMessage right
    (fun lane cell => RowLayout.recover capacity (ResponseCoefficients.decode domain (encoded lane)) cell)

theorem finishEncodedResponse_padded {width size coefficientBlocks block logSize : ℕ}
    (domain : Fin (2 ^ logSize) ↪ BabyBear) (enough : coefficientBlocks ≤ 2 ^ logSize)
    (capacity : size ≤ coefficientBlocks * block)
    (right : Fin size → Matrix (Fin width) (Fin width) BabyBear)
    (messages : Fin width → Fin size → BabyBear) :
    finishEncodedResponse domain capacity right (fun lane =>
      BlockEncoder.encode domain (RowLayout.padded (m := coefficientBlocks) (messages lane))) =
      MatrixResponse.finishMessage right messages := by
  apply congrArg (MatrixResponse.finishMessage right)
  funext lane cell
  rw [ResponseCoefficients.decode_encode domain (by simpa only [Fintype.card_fin] using enough),
    RowLayout.recover_padded]

noncomputable def extractSourceTable {Left : Type} {width size coefficientBlocks block logSize : ℕ}
    (domain : Fin (2 ^ logSize) → BabyBear) (capacity : size ≤ coefficientBlocks * block)
    (source : Fin (2 ^ logSize) → (Left × Fin width) → Fin block → BabyBear) :
    Left → Fin size → Fin width → BabyBear :=
  fun left cell channel => RowLayout.recover capacity
    (ResponseCoefficients.decode domain (fun position => source position (left, channel))) cell

open scoped BigOperators in
theorem finishEncodedResponse_source {Left : Type} [Fintype Left]
    {width size coefficientBlocks block logSize : ℕ} [NeZero coefficientBlocks] [NeZero block]
    (domain : Fin (2 ^ logSize) ↪ BabyBear) (enough : coefficientBlocks ≤ 2 ^ logSize)
    (capacity : size ≤ coefficientBlocks * block)
    (left : Left → Matrix (Fin width) (Fin width) BabyBear)
    (right : Fin size → Matrix (Fin width) (Fin width) BabyBear)
    (source : Fin (2 ^ logSize) → (Left × Fin width) → Fin block → BabyBear)
    (coded : CommonSource.RowsIn (BlockCode.code domain coefficientBlocks block) source) :
    finishEncodedResponse domain capacity right
      (fun lane => StructuredOpening.combine (MatrixResponse.weights left lane) source) =
      matrixEvaluation left right (extractSourceTable domain capacity source) := by
  classical
  rw [← foldedOpening_eq_matrixEvaluation]
  unfold finishEncodedResponse MatrixResponse.finishMessage foldedOpening
  apply Finset.sum_congr rfl
  intro cell _
  congr 1
  funext lane
  change RowLayout.recover capacity (ResponseCoefficients.decode domain
      (StructuredOpening.combine (MatrixResponse.weights left lane) source)) cell =
    leftResponse left (extractSourceTable domain capacity source) cell lane
  rw [ResponseCoefficients.decode_combine domain (by simpa only [Fintype.card_fin] using enough) _ source coded,
    ResponseCoefficients.recover_aggregate]
  simp only [MatrixResponse.weights, Fintype.sum_prod_type, leftResponse, Matrix.mulVec, dotProduct,
    Finset.sum_apply, extractSourceTable]

theorem finishResponse_eq_finishEncoded {width : ℕ} (leftVars logSize coefficientBlocks block : ℕ)
    (supported : logSize ≤ 26) (enough : coefficientBlocks ≤ 2 ^ logSize)
    (query : List (QueryPair width)) (response : List BabyWord) (finished : Fin width → BabyBear)
    (computed : finishResponse leftVars query response = some finished)
    (capacity : 2 ^ ((query.drop leftVars).map queryPairValue).length ≤ coefficientBlocks * block) :
    let suffix := (query.drop leftVars).map queryPairValue
    let domain := NTTButterfly.domain logSize (NativeNTTRoots.babyBearRoot logSize)
      (NativeNTTRoots.babyBearRoot_primitive logSize supported)
    finished = finishEncodedResponse domain capacity (FlatMatrixFold.weights suffix)
      (fun lane position coordinate =>
        view (encodeResponses logSize (2 ^ suffix.length) coefficientBlocks block width response)
          (lane.val * (2 ^ logSize * block) + position.val * block + coordinate.val)) := by
  intro suffix domain
  rw [finishResponse_eq_weighted leftVars query response finished computed]
  simp only [encodeResponses_at]
  have lanes :
      (fun (lane : Fin width) => NTTBlockEncoder.encode (NativeNTTRoots.babyBearRoot logSize)
        (responseCoefficients (2 ^ suffix.length) coefficientBlocks block response lane.val)) =
      (fun lane => BlockEncoder.encode domain (RowLayout.padded (m := coefficientBlocks)
        (fun cell : Fin (2 ^ suffix.length) => view response (lane.val * 2 ^ suffix.length + cell.val)))) := by
    funext lane
    exact NTTBlockEncoder.encode_eq _ (NativeNTTRoots.babyBearRoot_primitive logSize supported)
      enough _
  rw [lanes, finishEncodedResponse_padded domain enough]

def checkBatchClaims {width : ℕ} (leftVars : ℕ) (queries : List (List (QueryPair width)))
    (claims : BatchClaims) (raw : RawBatchResponses) : Bool :=
  match prepareGroups leftVars queries (raw.2.val.map Subtype.val) with
  | none => false
  | some (assignments, _) =>
    (List.range queries.length).all fun i => ((do
      let query ← queries[i]?
      let claim ← claims.val[i]?
      let group ← assignments[i]?
      let response ← raw.2.val[group]?
      let computed ← finishResponse leftVars query response.val
      pure (decide (List.ofFn computed = claim.val.map babyValue))) : Option Bool).getD false

theorem checkBatchClaims_at {width : ℕ} (leftVars : ℕ) (queries : List (List (QueryPair width)))
    (claims : BatchClaims) (raw : RawBatchResponses)
    (assignments : List ℕ) (groups : List (List BabyWord × List BabyWord))
    (prepared : prepareGroups leftVars queries (raw.2.val.map Subtype.val) = some (assignments, groups))
    (accepted : checkBatchClaims leftVars queries claims raw = true)
    (i : Fin queries.length) :
    ∃ claim group response computed,
      claims.val[i.val]? = some claim ∧ assignments[i.val]? = some group ∧
      raw.2.val[group]? = some response ∧
      finishResponse leftVars (queries.get i) response.val = some computed ∧
      List.ofFn computed = claim.val.map babyValue := by
  simp only [checkBatchClaims, prepared, List.all_eq_true, List.mem_range] at accepted
  have tested := accepted i.val i.isLt
  simp only [List.getElem?_eq_getElem i.isLt] at tested
  cases claimed : claims.val[i.val]? with
  | none => simp [claimed] at tested
  | some claim =>
    cases assigned : assignments[i.val]? with
    | none => simp [claimed, assigned] at tested
    | some group =>
      cases selected : raw.2.val[group]? with
      | none => simp [claimed, assigned, selected] at tested
      | some response =>
        cases folded : finishResponse leftVars (queries.get i) response.val with
        | none => simp [claimed, assigned, selected, List.get_eq_getElem] at folded tested
                  simp [folded] at tested
        | some result =>
          refine ⟨claim, group, response, result, rfl, rfl, selected, folded, ?_⟩
          simpa [claimed, assigned, selected, ← List.get_eq_getElem, folded] using tested


/-- A group's raw response is paired with the exact prefix of the queried
claim, including when another claim shares that prefix. -/
theorem grouped_response_at {width : ℕ} (leftVars : ℕ) (queries : List (List (QueryPair width)))
    (raw : RawBatchResponses) (assignments : List ℕ) (groups : List (List BabyWord × List BabyWord))
    (prepared : prepareGroups leftVars queries (raw.2.val.map Subtype.val) = some (assignments, groups))
    (i : Fin queries.length) (group : ℕ) (response : NativeBabyBearColumnAuthentication.Row)
    (assigned : assignments[i.val]? = some group) (received : raw.2.val[group]? = some response) :
    (structuredWeights ((queries.get i).take leftVars), response.val) ∈ groups := by
  obtain ⟨assignmentEq, responsesLength, groupEq⟩ := prepareGroups_spec leftVars queries _ _ _ prepared
  let keys := queryPrefixKeys leftVars queries
  have keysLength : keys.length = queries.length := by simp only [keys, queryPrefixKeys, List.length_map]
  let position : Fin keys.length := ⟨i.val, by rw [keysLength]; exact i.isLt⟩
  have assignmentBound : i.val < (BatchGrouping.compute keys).2.length := by
    rw [BatchGrouping.groups_length, keysLength]
    exact i.isLt
  have groupIndex : (BatchGrouping.groupOf keys position).val = group := by
    have atGroup : (BatchGrouping.compute keys).2[i.val]? = some group := by
      rw [← assignmentEq]
      exact assigned
    rw [List.getElem?_eq_getElem assignmentBound] at atGroup
    exact Option.some.inj atGroup
  have prefixAt : (BatchGrouping.compute keys).1[group]? = some ((queries.get i).take leftVars) := by
    rw [← groupIndex, List.getElem?_eq_getElem (BatchGrouping.groupOf keys position).isLt]
    rw [show (BatchGrouping.compute keys).1[(BatchGrouping.groupOf keys position).val] =
      (BatchGrouping.compute keys).1.get (BatchGrouping.groupOf keys position) from rfl, BatchGrouping.group_key]
    change some ((queries.map fun query => query.take leftVars)[i.val]'(by
      rw [List.length_map]
      exact i.isLt)) = some ((queries.get i).take leftVars)
    rw [List.getElem_map, List.get_eq_getElem]
  obtain ⟨representativeBound, representative⟩ := List.getElem?_eq_some_iff.mp prefixAt
  obtain ⟨responseBound, responseEq⟩ := List.getElem?_eq_some_iff.mp received
  rw [groupEq]
  have inZip : group < (((BatchGrouping.compute keys).1.map structuredWeights).zip
      (raw.2.val.map Subtype.val)).length := by
    simp only [List.length_zip, List.length_map]
    omega
  have member := List.getElem_mem inZip
  simpa only [List.getElem_zip, List.getElem_map, representative, responseEq] using member

/-- A checked claim in an accepted native batch retains its exact suffix
fold and its encoded structured group. -/
theorem checked_claim_encoded_group {width : ℕ} (g : Geometry) (coefficientBlocks leftVars : ℕ)
    (queries : List (List (QueryPair width))) (claims : BatchClaims)
    (random : List BabyWord) (raw : RawBatchResponses)
    (assignments : List ℕ) (groups : List (List BabyWord × List BabyWord)) (responses : Responses)
    (prepared : prepareGroups leftVars queries (raw.2.val.map Subtype.val) = some (assignments, groups))
    (encoded : prepareResponses g.height g.columns coefficientBlocks g.blockWidth width random raw.1.val groups = some responses)
    (accepted : checkBatchClaims leftVars queries claims raw = true) (i : Fin queries.length) :
    ∃ (claim response : NativeBabyBearColumnAuthentication.Row) (group : ℕ) (finished : Fin width → BabyBear),
      claims.val[i.val]? = some claim ∧ assignments[i.val]? = some group ∧ raw.2.val[group]? = some response ∧
      finishResponse leftVars (queries.get i) response.val = some finished ∧
      List.ofFn finished = claim.val.map babyValue ∧
      (structuredWeights ((queries.get i).take leftVars),
        encodeResponses g.height g.columns coefficientBlocks g.blockWidth width response.val) ∈ responses.groups := by
  obtain ⟨claim, group, response, finished, named, assigned, received, folded, matched⟩ :=
    checkBatchClaims_at leftVars queries claims raw assignments groups prepared accepted i
  have member := grouped_response_at leftVars queries raw assignments groups prepared i group response assigned received
  have normalized := (prepareResponses_spec _ _ _ _ _ _ _ _ _ encoded).2.2.2.2.2
  refine ⟨claim, response, group, finished, named, assigned, received, folded, matched, ?_⟩
  rw [normalized]
  exact List.mem_map.mpr ⟨_, member, rfl⟩

/-- Once a claim has passed its suffix check, any disagreement with the
reference evaluation implies a difference in at least one encoded lane. -/
theorem false_claim_differing_lane {width : ℕ} (leftVars logSize coefficientBlocks block : ℕ)
    (supported : logSize ≤ 26) (enough : coefficientBlocks ≤ 2 ^ logSize)
    (query : List (QueryPair width)) (response claim : List BabyWord) (finished : Fin width → BabyBear)
    (computed : finishResponse leftVars query response = some finished)
    (checked : List.ofFn finished = claim.map babyValue)
    (capacity : 2 ^ ((query.drop leftVars).map queryPairValue).length ≤ coefficientBlocks * block)
    (reference : Fin width → Fin (2 ^ logSize) → Fin block → BabyBear) :
    let suffix := (query.drop leftVars).map queryPairValue
    let domain := NTTButterfly.domain logSize (NativeNTTRoots.babyBearRoot logSize)
      (NativeNTTRoots.babyBearRoot_primitive logSize supported)
    List.ofFn (finishEncodedResponse domain capacity (FlatMatrixFold.weights suffix) reference) ≠
      claim.map babyValue →
    ∃ lane, reference lane ≠ fun position coordinate =>
      view (encodeResponses logSize (2 ^ suffix.length) coefficientBlocks block width response)
        (lane.val * (2 ^ logSize * block) + position.val * block + coordinate.val) := by
  classical
  intro suffix domain different
  by_contra noLane
  have same : reference = fun lane position coordinate =>
      view (encodeResponses logSize (2 ^ suffix.length) coefficientBlocks block width response)
        (lane.val * (2 ^ logSize * block) + position.val * block + coordinate.val) := by
    funext lane
    by_contra mismatch
    exact noLane ⟨lane, mismatch⟩
  apply different
  rw [same, ← finishResponse_eq_finishEncoded leftVars logSize coefficientBlocks block supported
    enough query response finished computed capacity]
  exact checked

/-- The verifier checks the original claims only after its batch column
stage has accepted. A column-stage success alone does not accept a claim. -/
def verifyBatchClaims (g : Geometry) (width numVars coefficientBlocks leftVars fuel : ℕ)
    (queries : BatchQueries) (claims : BatchClaims) (raw : RawBatchResponses)
    (parent : NativeTranscript.Transcript) (context root : Digest)
    (domain count : NativeUsizeMessage.Usize) (columns : List Column) : Program Bool :=
  match interpretBatch width numVars queries claims with
  | none => .pure false
  | some checked =>
    OracleProgram.bind (verifyBoundBatch g width numVars coefficientBlocks leftVars fuel
      queries claims raw parent context root domain count columns) fun verified =>
      .pure (verified && checkBatchClaims leftVars checked claims raw)

theorem verifyBatchClaims_origin (g : Geometry) (width numVars coefficientBlocks leftVars fuel : ℕ)
    (queries : BatchQueries) (claims : BatchClaims) (raw : RawBatchResponses)
    (parent : NativeTranscript.Transcript) (context root : Digest)
    (domain count : NativeUsizeMessage.Usize) (columns : List Column) (world : World)
    (accepted : (run (verifyBatchClaims g width numVars coefficientBlocks leftVars fuel
      queries claims raw parent context root domain count columns) world).run.1 = true) :
    ∃ checked, interpretBatch width numVars queries claims = some checked ∧
      (run (verifyBoundBatch g width numVars coefficientBlocks leftVars fuel
        queries claims raw parent context root domain count columns) world).run.1 = true ∧
      checkBatchClaims leftVars checked claims raw = true := by
  cases interpreted : interpretBatch width numVars queries claims with
  | none =>
    simp only [verifyBatchClaims, interpreted, run, CanonicalTranscriptSampler.run_pure, Bool.false_eq_true] at accepted
  | some checked =>
    simp only [verifyBatchClaims, interpreted, OracleProgram.run_bind, ObservationReplay.run_bind,
      run, CanonicalTranscriptSampler.run_pure, Bool.and_eq_true] at accepted
    exact ⟨checked, rfl, accepted⟩

/-- The retained block-code wire fields have the same layout in both
fields. The BabyBear modulus and raw Montgomery root are checked below. -/
abbrev BatchParameters := NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored

def babyModulusBytes : NativePrefixCodec.Vector InputIndexedOracle.Byte :=
  ⟨NativeTranscript.utf8 "2013265921", by decide +kernel⟩

def contextInput (parameters : BatchParameters) : Input :=
  NativeBrakedownContext.domain ++ NativeGoldBlockCodeContext.contextCodec.encode
    (babyModulusBytes, parameters.numVariables, parameters.width, parameters.leftVariables,
      parameters.queries, parameters.code.blockWidth, parameters.code.blocks,
      NativeGoldBlockCode.domain, parameters.code)

theorem contextInput_injective : Function.Injective contextInput := by
  intro left right same
  apply NativeGoldBlockCodeContext.contextFields_injective
  have decoded := NativeGoldBlockCodeContext.contextCodec.encode_injective (List.append_cancel_left same)
  have replaceModulus := congrArg (fun fields : NativeGoldBlockCodeContext.ContextFields =>
    (NativeBrakedownContext.modulus, fields.2)) decoded
  exact replaceModulus

def admitCode (code : NativeGoldBlockCode.Stored) : Bool :=
  let logSize := NativeGoldBlockCode.logSize code
  decide (5 ≤ logSize ∧ logSize ≤ 26 ∧ code.blocks.val = 2 ^ logSize ∧
    code.messageBlocks.val = NativeGoldBlockCode.paddedBlocks code.messageLength.val code.blockWidth.val ∧
    code.messageBlocks.val < code.blocks.val ∧ code.modulus = babyModulusBytes ∧
    code.domainRoot = NativeFieldWire.babyU64
      (NativeFieldRepresentation.babyOfValue (NativeNTTRoots.babyBearRoot logSize)))

/-- Build the verifier geometry and the context hash from one checked
parameter object before running the BabyBear batch claim verifier. -/
def verifyFromParameters (parameters : BatchParameters) (fuel : ℕ)
    (queries : BatchQueries) (claims : BatchClaims) (raw : RawBatchResponses)
    (parent : NativeTranscript.Transcript) (root : Digest) (columns : List Column) : Program Bool :=
  if admitCode parameters.code then
    match NativeBrakedownParameters.build NativeGoldBlockCode.description parameters with
    | none => .pure false
    | some g => .hash (contextInput parameters) fun context =>
      verifyBatchClaims g parameters.width.val parameters.numVariables.val parameters.code.messageBlocks.val
        parameters.leftVariables.val fuel queries claims raw parent context root
        parameters.code.blocks parameters.queries columns
  else .pure false

theorem verifyFromParameters_origin (parameters : BatchParameters) (fuel : ℕ)
    (queries : BatchQueries) (claims : BatchClaims) (raw : RawBatchResponses)
    (parent : NativeTranscript.Transcript) (root : Digest) (columns : List Column) (world : World)
    (accepted : (run (verifyFromParameters parameters fuel queries claims raw parent root columns) world).run.1 = true) :
    admitCode parameters.code = true ∧
    ∃ g, NativeBrakedownParameters.build NativeGoldBlockCode.description parameters = some g ∧
      let bytes := contextInput parameters
      let digest := InputIndexedOracle.sha512 world bytes
      let inner := verifyBatchClaims g parameters.width.val parameters.numVariables.val parameters.code.messageBlocks.val
        parameters.leftVariables.val fuel queries claims raw parent digest root
        parameters.code.blocks parameters.queries columns
      (run inner world).run.1 = true ∧
      (run (verifyFromParameters parameters fuel queries claims raw parent root columns) world).run.2 =
        NativeTranscript.Observation.hash bytes (List.ofFn digest) :: (run inner world).run.2 := by
  by_cases admitted : admitCode parameters.code = true
  · cases built : NativeBrakedownParameters.build NativeGoldBlockCode.description parameters with
    | none =>
      simp only [verifyFromParameters, ite_eq_left admitted, built, run,
        CanonicalTranscriptSampler.run_pure, Bool.false_eq_true] at accepted
    | some g =>
      refine ⟨admitted, g, rfl, ?_, ?_⟩
      · simpa only [verifyFromParameters, ite_eq_left admitted, built, run, ObservationReplay.hash,
          ObservationReplay.run_bind, WriterT.run_mk] using accepted
      · simp only [verifyFromParameters, ite_eq_left admitted, built, run, ObservationReplay.hash,
          ObservationReplay.run_bind, WriterT.run_mk, List.singleton_append]
  · simp only [verifyFromParameters, ite_eq_right admitted, run,
      CanonicalTranscriptSampler.run_pure, Bool.false_eq_true] at accepted

/-- Acceptance of a parameterized batch provides the actual shared field
collector and index draw, as well as the checked structured group for
every original claim ordinal. -/
theorem verifyFromParameters_checked_groups (parameters : BatchParameters) (fuel : ℕ)
    (queries : BatchQueries) (claims : BatchClaims) (raw : RawBatchResponses)
    (parent : NativeTranscript.Transcript) (root : Digest) (columns : List Column) (world : World)
    (accepted : (run (verifyFromParameters parameters fuel queries claims raw parent root columns) world).run.1 = true) :
    ∃ (g : Geometry) (checked : List (List (QueryPair parameters.width.val)))
      (state : NativeFieldVector.State) (next : NativeTranscript.Transcript)
      (assignments : List ℕ) (groups : List (List BabyWord × List BabyWord))
      (responses : Responses) (draw : Fin parameters.queries.val → Fin (2 ^ g.height)),
      NativeBrakedownParameters.build NativeGoldBlockCode.description parameters = some g ∧
      interpretBatch parameters.width.val parameters.numVariables.val queries claims = some checked ∧
      let context := InputIndexedOracle.sha512 world (contextInput parameters)
      (run (batchRandom g fuel (bindBatchQueries parent context root queries claims)) world).run.1 = .finished state next ∧
      prepareGroups parameters.leftVariables.val checked (raw.2.val.map Subtype.val) = some (assignments, groups) ∧
      prepareResponses g.height g.columns parameters.code.messageBlocks.val g.blockWidth parameters.width.val
        (state.values.map fun (value : ℕ) => NativeFieldRepresentation.babyOfValue (value : BabyBear))
        raw.1.val groups = some responses ∧
      NativeIndexFirstReadLaw.values g.height (bindBatchResponses next raw)
        NativeGoldPcsColumns.label parameters.code.blocks parameters.queries world = some draw ∧
      (run (verifyDraws g parameters.width.val responses root draw columns) world).run.1 = true ∧
      ∀ i : Fin checked.length,
        ∃ (claim response : NativeBabyBearColumnAuthentication.Row) (group : ℕ)
          (finished : Fin parameters.width.val → BabyBear),
          claims.val[i.val]? = some claim ∧ assignments[i.val]? = some group ∧ raw.2.val[group]? = some response ∧
          finishResponse parameters.leftVariables.val (checked.get i) response.val = some finished ∧
          List.ofFn finished = claim.val.map babyValue ∧
          (structuredWeights ((checked.get i).take parameters.leftVariables.val),
            encodeResponses g.height g.columns parameters.code.messageBlocks.val g.blockWidth
              parameters.width.val response.val) ∈ responses.groups := by
  obtain ⟨_, g, built, inner, _⟩ :=
    verifyFromParameters_origin parameters fuel queries claims raw parent root columns world accepted
  let context := InputIndexedOracle.sha512 world (contextInput parameters)
  obtain ⟨checked, interpreted, columnsAccepted, claimsAccepted⟩ :=
    verifyBatchClaims_origin g parameters.width.val parameters.numVariables.val parameters.code.messageBlocks.val
      parameters.leftVariables.val fuel queries claims raw parent context root parameters.code.blocks parameters.queries
      columns world inner
  obtain ⟨actual, state, next, decoded, finished, _, checkedBatch⟩ :=
    verifyBoundBatch_origin g parameters.width.val parameters.numVariables.val parameters.code.messageBlocks.val
      parameters.leftVariables.val fuel queries claims raw parent context root parameters.code.blocks parameters.queries
      columns world columnsAccepted
  cases Option.some.inj (decoded.symm.trans interpreted)
  obtain ⟨assignments, groups, responses, draw, prepared, normalized, sampled, verified, _, _, _⟩ :=
    verifyBatch_accepted g parameters.code.messageBlocks.val parameters.leftVariables.val checked _ raw
      next parameters.code.blocks parameters.queries root columns world checkedBatch
  exact ⟨g, checked, state, next, assignments, groups, responses, draw, built, interpreted, finished,
    prepared, normalized, sampled, verified,
    checked_claim_encoded_group g parameters.code.messageBlocks.val parameters.leftVariables.val checked claims _ raw
      assignments groups responses prepared normalized claimsAccepted⟩

theorem verify_run (g : Geometry) (width index : ℕ) (responses : Responses)
    (root : Digest) (column : Column) (world : World) :
    (run (verify g width index responses root column) world).run =
      let packet := (run (NativeBabyBearColumnAuthentication.verify g.height index root column) world).run
      (packet.1 && check g width index responses column.values.val, packet.2) := by
  simp only [verify, OracleProgram.run_bind, ObservationReplay.run_bind, run,
    CanonicalTranscriptSampler.run_pure, List.append_nil]

/-- Both the random test and every structured group hold on the raw
payload extracted from the common prechallenge checkpoint. -/
theorem accepted_snapshot_equations (g : Geometry) (heightFits : g.height < 64) (width : ℕ)
    (index : Fin (2 ^ g.height)) (responses : Responses) (dummy context root : Digest) (column : Column)
    (world : World) (history : List NativeTranscript.Observation) (truthful : ObservationReplay.Agrees world history)
    (observed : (run (verify g width index.val responses root column) world).run.2.Sublist history)
    (accepted : (run (verify g width index.val responses root column) world).run.1 = true)
    (input : Input) (offset : ℕ) (values : Input) (positive : values ≠ [])
    (read : NativeTranscript.Observation.output input offset values ∈ history)
    (mentioned : (context, root) ∈ NativeParentLedger.direct input)
    (safe : ¬CheckpointAvailability.Disagreement NativeBabyBearColumnAuthentication.encoding dummy
      NativeMerkleShapeFamily.shape
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy history).2) :
    ∃ log : MerkleTreeExtractor.QueryLog Input Digest, ∃ row : NativeBabyBearColumnAuthentication.Row,
      ⟨(context, ⟨g.height, heightFits⟩), ⟨root, log⟩⟩ ∈
        (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy history).2.checkpoints.checkpoints ∧
      MerkleAvailability.payloadAt NativeBabyBearColumnAuthentication.encoding dummy log root
        (BinaryTree.SkeletonLeafIndex.perfectEquiv g.height index) = some row ∧
      shape g width index.val responses row.val = true ∧
      ∀ lane < width, ∀ coordinate < g.blockWidth,
        let atIndex := lane * g.stride + index.val * g.blockWidth + coordinate
        dot g.rows g.blockWidth responses.random row.val lane coordinate = view responses.test atIndex ∧
          ∀ group ∈ responses.groups,
            dot g.rows g.blockWidth group.1 row.val lane coordinate = view group.2 atIndex := by
  rw [verify_run] at observed accepted
  simp only [Bool.and_eq_true] at accepted
  obtain ⟨log, recorded, extracted⟩ := NativeBabyBearColumnAuthentication.accepted_payload_at_snapshot
    dummy context root ⟨g.height, heightFits⟩ index column world history truthful observed accepted.1
    input offset values positive read mentioned safe
  exact ⟨log, column.values, recorded, extracted, (check_iff g width index.val responses column.values.val).mp accepted.2⟩

/-- The positions whose fixed checkpoint rows satisfy every response test. -/
noncomputable def matchingPositions (g : Geometry) (width : ℕ) (responses : Responses)
    (dummy root : Digest) (log : MerkleTreeExtractor.QueryLog Input Digest) : Finset (Fin (2 ^ g.height)) :=
  Finset.univ.filter fun position =>
    (MerkleAvailability.payloadAt NativeBabyBearColumnAuthentication.encoding dummy log root
      (BinaryTree.SkeletonLeafIndex.perfectEquiv g.height position)).elim false
      (fun row => check g width position.val responses row.val)

/-- Each draw of an accepted opening passes every response test at its
authenticated position in the recorded checkpoint, including repeated draws. -/
theorem accepted_draws_mem_recorded_matchingPositions (g : Geometry) (width : ℕ) (responses : Responses)
    (dummy context root : Digest) (heightFits : g.height < 64) (log : MerkleTreeExtractor.QueryLog Input Digest)
    {count : ℕ} (draw : Fin count → Fin (2 ^ g.height)) (columns : List Column) (world : World)
    (history : List NativeTranscript.Observation) (truthful : ObservationReplay.Agrees world history)
    (visible : (run (verifyDraws g width responses root draw columns) world).run.2.Sublist history)
    (accepted : (run (verifyDraws g width responses root draw columns) world).run.1 = true)
    (recorded : ⟨(context, ⟨g.height, heightFits⟩), ⟨root, log⟩⟩ ∈
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy history).2.checkpoints.checkpoints)
    (safe : ¬CheckpointAvailability.Disagreement NativeBabyBearColumnAuthentication.encoding dummy
      NativeMerkleShapeFamily.shape (NativeRootFamilyHistory.reconstruct
        NativeBabyBearColumnAuthentication.encoding dummy history).2) :
    ∀ i, draw i ∈ matchingPositions g width responses dummy root log := by
  intro i
  obtain ⟨column, _, checked, observed⟩ := verifyDraws_covers g width responses root draw columns world accepted i
  rw [verify_run] at checked observed
  simp only [Bool.and_eq_true] at checked
  have payload := NativeBabyBearColumnAuthentication.accepted_payload_at_recorded_checkpoint dummy context root
    ⟨g.height, heightFits⟩ (draw i) column world history truthful (observed.trans visible) checked.1 log recorded safe
  simpa only [matchingPositions, Finset.mem_filter, Finset.mem_univ, true_and, payload, Option.elim_some] using checked.2

/-- A false coded structured response can match only on columns where the
reference agrees with it or where the snapshot does not follow the reference. -/
theorem matchingPositions_card_le_of_false_response_on_matches (g : Geometry) (width message coefficientBlocks : ℕ)
    [NeZero g.blockWidth] (supported : g.height ≤ 26)
    (positive : 0 < coefficientBlocks) (enough : coefficientBlocks ≤ 2 ^ g.height)
    (stride : g.stride = 2 ^ g.height * g.blockWidth)
    (responses : Responses) (dummy root : Digest) (log : MerkleTreeExtractor.QueryLog Input Digest)
    (weights raw : List BabyWord) (lane : Fin width)
    (group : (weights, encodeResponses g.height message coefficientBlocks g.blockWidth width raw) ∈ responses.groups)
    (candidate : Fin (2 ^ g.height) → Fin g.blockWidth → BabyBear)
    (coded : candidate ∈ BlockCode.code
      (NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
        (NativeNTTRoots.babyBearRoot_primitive g.height supported)) coefficientBlocks g.blockWidth)
    (different : candidate ≠ fun position coordinate =>
      view (encodeResponses g.height message coefficientBlocks g.blockWidth width raw)
        (lane.val * (2 ^ g.height * g.blockWidth) + position.val * g.blockWidth + coordinate.val))
    (exceptions : Finset (Fin (2 ^ g.height)))
    (fits : ∀ position ∉ exceptions, ∀ row : NativeBabyBearColumnAuthentication.Row,
      MerkleAvailability.payloadAt NativeBabyBearColumnAuthentication.encoding dummy log root
        (BinaryTree.SkeletonLeafIndex.perfectEquiv g.height position) = some row →
      ∀ coordinate : Fin g.blockWidth,
        dot g.rows g.blockWidth weights row.val lane.val coordinate.val = candidate position coordinate) :
    (matchingPositions g width responses dummy root log).card ≤ (exceptions ∩ matchingPositions g width responses dummy root log).card + (coefficientBlocks - 1) := by
  classical
  let expected := fun (position : Fin (2 ^ g.height)) (coordinate : Fin g.blockWidth) =>
    view (encodeResponses g.height message coefficientBlocks g.blockWidth width raw)
      (lane.val * (2 ^ g.height * g.blockWidth) + position.val * g.blockWidth + coordinate.val)
  let agrees := Finset.univ.filter (fun position => candidate position = expected position)
  have covered : matchingPositions g width responses dummy root log ⊆ (exceptions ∩ matchingPositions g width responses dummy root log) ∪ agrees := by
    intro position member
    by_cases exceptional : position ∈ exceptions
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨exceptional, member⟩)
    apply Finset.mem_union_right
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    have checked := (Finset.mem_filter.mp member).2
    cases available : MerkleAvailability.payloadAt NativeBabyBearColumnAuthentication.encoding dummy log root
        (BinaryTree.SkeletonLeafIndex.perfectEquiv g.height position) with
    | none => simp only [available, Option.elim_none, Bool.false_eq_true] at checked
    | some row =>
      simp only [available, Option.elim_some] at checked
      funext coordinate
      have tested := ((check_iff g width position.val responses row.val).mp checked).2
        lane.val lane.isLt coordinate.val coordinate.isLt
      have comparison := tested.2 _ group
      rw [stride] at comparison
      exact (fits position exceptional row available coordinate).symm.trans comparison
  have comparisonC := encodeResponses_lane_mem_code g.height message coefficientBlocks g.blockWidth width
    supported enough raw lane
  have distance := Code.minDist_le_dist coded comparisonC different
  rw [BlockCode.minDist _ _ _ positive, Fintype.card_fin] at distance
  have partition := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (2 ^ g.height)))) (p := fun position => candidate position = expected position)
  simp only [Finset.card_univ, Fintype.card_fin] at partition
  change agrees.card + hammingDist candidate expected = 2 ^ g.height at partition
  have count : agrees.card ≤ coefficientBlocks - 1 := by
    change 2 ^ g.height - coefficientBlocks + 1 ≤ hammingDist candidate expected at distance
    omega
  exact (Finset.card_le_card covered).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left count _))

theorem matchingPositions_card_le_of_false_response (g : Geometry) (width message coefficientBlocks : ℕ)
    [NeZero g.blockWidth] (supported : g.height ≤ 26)
    (positive : 0 < coefficientBlocks) (enough : coefficientBlocks ≤ 2 ^ g.height)
    (stride : g.stride = 2 ^ g.height * g.blockWidth)
    (responses : Responses) (dummy root : Digest) (log : MerkleTreeExtractor.QueryLog Input Digest)
    (weights raw : List BabyWord) (lane : Fin width)
    (group : (weights, encodeResponses g.height message coefficientBlocks g.blockWidth width raw) ∈ responses.groups)
    (candidate : Fin (2 ^ g.height) → Fin g.blockWidth → BabyBear)
    (coded : candidate ∈ BlockCode.code
      (NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
        (NativeNTTRoots.babyBearRoot_primitive g.height supported)) coefficientBlocks g.blockWidth)
    (different : candidate ≠ fun position coordinate =>
      view (encodeResponses g.height message coefficientBlocks g.blockWidth width raw)
        (lane.val * (2 ^ g.height * g.blockWidth) + position.val * g.blockWidth + coordinate.val))
    (exceptions : Finset (Fin (2 ^ g.height)))
    (fits : ∀ position ∉ exceptions, ∀ row : NativeBabyBearColumnAuthentication.Row,
      MerkleAvailability.payloadAt NativeBabyBearColumnAuthentication.encoding dummy log root
        (BinaryTree.SkeletonLeafIndex.perfectEquiv g.height position) = some row →
      ∀ coordinate : Fin g.blockWidth,
        dot g.rows g.blockWidth weights row.val lane.val coordinate.val = candidate position coordinate) :
    (matchingPositions g width responses dummy root log).card ≤ exceptions.card + (coefficientBlocks - 1) := by
  exact (matchingPositions_card_le_of_false_response_on_matches g width message coefficientBlocks supported
    positive enough stride responses dummy root log weights raw lane group candidate coded different exceptions fits).trans
    (Nat.add_le_add_right (Finset.card_le_card Finset.inter_subset_left) _)

/-- The checkpoint fixes one entire matrix before any query weights are
selected. Unavailable positions use zero in the total decoder input. -/
noncomputable def snapshotWord (g : Geometry) (dummy root : Digest)
    (log : MerkleTreeExtractor.QueryLog Input Digest) :
    Fin (2 ^ g.height) → Fin g.rows → Fin g.blockWidth → BabyBear :=
  fun position row coordinate =>
    (MerkleAvailability.payloadAt NativeBabyBearColumnAuthentication.encoding dummy log root
      (BinaryTree.SkeletonLeafIndex.perfectEquiv g.height position)).elim 0
      (fun payload => view payload.val (row.val * g.blockWidth + coordinate.val))

noncomputable def matchingDisagreements (g : Geometry) (width : ℕ) (responses : Responses)
    (dummy root : Digest) (log : MerkleTreeExtractor.QueryLog Input Digest)
    (source : Fin (2 ^ g.height) → Fin g.rows → Fin g.blockWidth → BabyBear) : Finset (Fin (2 ^ g.height)) :=
  (Finset.univ.filter fun position => snapshotWord g dummy root log position ≠ source position) ∩
    matchingPositions g width responses dummy root log

open scoped BigOperators in
theorem matchingPositions_card_le_on_nearby_disagreements (g : Geometry) (width message coefficientBlocks : ℕ)
    [NeZero g.blockWidth] (supported : g.height ≤ 26)
    (positive : 0 < coefficientBlocks) (enough : coefficientBlocks ≤ 2 ^ g.height)
    (stride : g.stride = 2 ^ g.height * g.blockWidth)
    (responses : Responses) (dummy root : Digest) (log : MerkleTreeExtractor.QueryLog Input Digest)
    (weights raw : List BabyWord) (lane : Fin width)
    (group : (weights, encodeResponses g.height message coefficientBlocks g.blockWidth width raw) ∈ responses.groups)
    (radius : ℕ) :
    let code := BlockCode.code (NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
      (NativeNTTRoots.babyBearRoot_primitive g.height supported)) coefficientBlocks g.blockWidth
    let word := snapshotWord g dummy root log
    let source := CommonSource.decode (code : Set (Fin (2 ^ g.height) → Fin g.blockWidth → BabyBear)) radius word
    let candidate := StructuredOpening.combine (fun row : Fin g.rows => view weights (lane.val * g.rows + row.val)) source
    (∃ nearby, CommonSource.RowsIn code nearby ∧ hammingDist word nearby ≤ radius) →
    (candidate ≠ fun position coordinate => view
      (encodeResponses g.height message coefficientBlocks g.blockWidth width raw)
      (lane.val * (2 ^ g.height * g.blockWidth) + position.val * g.blockWidth + coordinate.val)) →
    (matchingPositions g width responses dummy root log).card ≤ (matchingDisagreements g width responses dummy root log source).card + (coefficientBlocks - 1) := by
  classical
  intro code word source candidate near different
  have decoded : CommonSource.RowsIn code source ∧ hammingDist word source ≤ radius :=
    CommonSource.decode_nearby code radius word near
  have coded : candidate ∈ code := StructuredOpening.combine_mem code _ source decoded.1
  let exceptions := Finset.univ.filter (fun position => word position ≠ source position)
  apply matchingPositions_card_le_of_false_response_on_matches g width message coefficientBlocks supported positive enough
    stride responses dummy root log weights raw lane group candidate coded different exceptions
  intro position ordinary payload recovered coordinate
  have equal : word position = source position := by
    by_contra different
    exact ordinary (Finset.mem_filter.mpr ⟨Finset.mem_univ _, different⟩)
  have entry (row : Fin g.rows) :
      source position row coordinate = view payload.val (row.val * g.blockWidth + coordinate.val) := by
    rw [← equal]
    change snapshotWord g dummy root log position row coordinate = _
    simp only [snapshotWord, recovered, Option.elim_some]
  change dot g.rows g.blockWidth weights payload.val lane.val coordinate.val =
    (∑ row : Fin g.rows, view weights (lane.val * g.rows + row.val) • source position row) coordinate
  simp only [dot, ← List.sum_eq_foldl, List.sum_ofFn, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, entry]

open scoped BigOperators in
theorem matchingPositions_card_le_of_nearby_decode (g : Geometry) (width message coefficientBlocks : ℕ)
    [NeZero g.blockWidth] (supported : g.height ≤ 26)
    (positive : 0 < coefficientBlocks) (enough : coefficientBlocks ≤ 2 ^ g.height)
    (stride : g.stride = 2 ^ g.height * g.blockWidth)
    (responses : Responses) (dummy root : Digest) (log : MerkleTreeExtractor.QueryLog Input Digest)
    (weights raw : List BabyWord) (lane : Fin width)
    (group : (weights, encodeResponses g.height message coefficientBlocks g.blockWidth width raw) ∈ responses.groups)
    (radius : ℕ) :
    let code := BlockCode.code (NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
      (NativeNTTRoots.babyBearRoot_primitive g.height supported)) coefficientBlocks g.blockWidth
    let word := snapshotWord g dummy root log
    let source := CommonSource.decode (code : Set (Fin (2 ^ g.height) → Fin g.blockWidth → BabyBear)) radius word
    let candidate := StructuredOpening.combine (fun row : Fin g.rows => view weights (lane.val * g.rows + row.val)) source
    (∃ nearby, CommonSource.RowsIn code nearby ∧ hammingDist word nearby ≤ radius) →
    (candidate ≠ fun position coordinate => view
      (encodeResponses g.height message coefficientBlocks g.blockWidth width raw)
      (lane.val * (2 ^ g.height * g.blockWidth) + position.val * g.blockWidth + coordinate.val)) →
    (matchingPositions g width responses dummy root log).card ≤ radius + (coefficientBlocks - 1) := by
  intro code word source candidate near different
  have estimate := matchingPositions_card_le_on_nearby_disagreements g width message coefficientBlocks
    supported positive enough stride responses dummy root log weights raw lane group radius near different
  have distance : hammingDist word source ≤ radius := (CommonSource.decode_nearby code radius word near).2
  exact estimate.trans (Nat.add_le_add_right ((Finset.card_le_card Finset.inter_subset_left).trans distance) _)

/-- A false checked claim relative to the common nearby source bounds the
entire matching set. The differing lane is derived inside the reduction. -/
theorem matchingPositions_card_le_of_nearby_false_claim (g : Geometry) {width : ℕ}
    (leftVars coefficientBlocks : ℕ) [NeZero g.blockWidth]
    (supported : g.height ≤ 26) (positive : 0 < coefficientBlocks) (enough : coefficientBlocks ≤ 2 ^ g.height)
    (stride : g.stride = 2 ^ g.height * g.blockWidth)
    (responses : Responses) (dummy root : Digest) (log : MerkleTreeExtractor.QueryLog Input Digest)
    (weights response claim : List BabyWord) (query : List (QueryPair width))
    (finished : Fin width → BabyBear) (computed : finishResponse leftVars query response = some finished)
    (checked : List.ofFn finished = claim.map babyValue)
    (capacity : 2 ^ ((query.drop leftVars).map queryPairValue).length ≤ coefficientBlocks * g.blockWidth)
    (radius : ℕ) :
    let suffix := (query.drop leftVars).map queryPairValue
    let domain := NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
      (NativeNTTRoots.babyBearRoot_primitive g.height supported)
    let code := BlockCode.code domain coefficientBlocks g.blockWidth
    let word := snapshotWord g dummy root log
    let source := CommonSource.decode (code : Set (Fin (2 ^ g.height) → Fin g.blockWidth → BabyBear)) radius word
    let reference := fun (lane : Fin width) =>
      StructuredOpening.combine (fun row : Fin g.rows => view weights (lane.val * g.rows + row.val)) source
    (weights, encodeResponses g.height (2 ^ suffix.length) coefficientBlocks g.blockWidth width response) ∈ responses.groups →
    (∃ nearby, CommonSource.RowsIn code nearby ∧ hammingDist word nearby ≤ radius) →
    List.ofFn (finishEncodedResponse domain capacity (FlatMatrixFold.weights suffix) reference) ≠ claim.map babyValue →
    (matchingPositions g width responses dummy root log).card ≤ radius + (coefficientBlocks - 1) := by
  intro suffix domain code word source reference group near different
  obtain ⟨lane, differs⟩ := false_claim_differing_lane leftVars g.height coefficientBlocks g.blockWidth
    supported enough query response claim finished computed checked capacity reference different
  exact matchingPositions_card_le_of_nearby_decode g width (2 ^ suffix.length) coefficientBlocks
    supported positive enough stride responses dummy root log weights response lane group radius near differs

/-- A false checked claim forces a distinct full table fitting every matching column
whenever a matching set of interpolation size or larger is locally coded. -/
theorem alternative_table_of_locally_coded_false_claim (g : Geometry) {width : ℕ}
    (leftVars coefficientBlocks : ℕ) [NeZero g.blockWidth] [NeZero coefficientBlocks] [Nonempty (Fin g.rows)]
    (supported : g.height ≤ 26) (positive : 0 < coefficientBlocks) (enough : coefficientBlocks ≤ 2 ^ g.height)
    (stride : g.stride = 2 ^ g.height * g.blockWidth)
    (responses : Responses) (dummy root : Digest) (log : MerkleTreeExtractor.QueryLog Input Digest)
    (weights response claim : List BabyWord) (query : List (QueryPair width))
    (finished : Fin width → BabyBear) (computed : finishResponse leftVars query response = some finished)
    (checked : List.ofFn finished = claim.map babyValue)
    (capacity : 2 ^ ((query.drop leftVars).map queryPairValue).length ≤ coefficientBlocks * g.blockWidth)
    (radius : ℕ) :
    let suffix := (query.drop leftVars).map queryPairValue
    let domain := NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
      (NativeNTTRoots.babyBearRoot_primitive g.height supported)
    let code := BlockCode.code domain coefficientBlocks g.blockWidth
    let word := snapshotWord g dummy root log
    let source := CommonSource.decode (code : Set (Fin (2 ^ g.height) → Fin g.blockWidth → BabyBear)) radius word
    let reference := fun (lane : Fin width) =>
      StructuredOpening.combine (fun row : Fin g.rows => view weights (lane.val * g.rows + row.val)) source
    (weights, encodeResponses g.height (2 ^ suffix.length) coefficientBlocks g.blockWidth width response) ∈ responses.groups →
    (∃ nearby, CommonSource.RowsIn code nearby ∧ hammingDist word nearby ≤ radius) →
    List.ofFn (finishEncodedResponse domain capacity (FlatMatrixFold.weights suffix) reference) ≠ claim.map babyValue →
    let fitting := matchingPositions g width responses dummy root log
    let select := Function.Embedding.subtype (fun p => p ∈ fitting)
    (coefficientBlocks ≤ fitting.card →
      CommonSource.RowsIn (BlockCode.code (select.trans domain) coefficientBlocks g.blockWidth)
      (fun p => word (select p))) →
    ∃ table : Fin g.rows → Fin coefficientBlocks → Fin g.blockWidth → BabyBear,
      table ≠ (fun r => ResponseCoefficients.decode domain (fun p => source p r)) ∧
      ∀ p ∈ fitting, ∀ r, BlockEncoder.encode domain (table r) p = word p r := by
  classical
  intro suffix domain code word source reference group near wrong fitting select localCode
  by_cases small : fitting.card < coefficientBlocks
  · exact ResponseCoefficients.alternative_on_fewer_columns domain fitting word _ small (by simpa using enough)
  have large : coefficientBlocks ≤ fitting.card := by omega
  obtain ⟨table, fits, _⟩ := (ResponseCoefficients.locally_coded_iff_unique_extension domain select word
    (by simpa only [Fintype.card_coe] using large)).mp (localCode large)
  have agrees p (hp : p ∈ fitting) r := fits ⟨p, hp⟩ r
  refine ⟨table, ?_, agrees⟩
  intro same
  have coded := (CommonSource.decode_nearby code radius word near).1
  have equal p (hp : p ∈ fitting) : word p = source p := by
    funext r
    have atColumn := agrees p hp r
    rw [same] at atColumn
    exact atColumn.symm.trans (congrFun (ResponseCoefficients.encode_decode domain _ (coded r)) p)
  have clean : matchingDisagreements g width responses dummy root log source = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨bad, good⟩ := Finset.mem_inter.mp hp
    exact (Finset.mem_filter.mp bad).2 (equal p good)
  obtain ⟨lane, differs⟩ := false_claim_differing_lane leftVars g.height coefficientBlocks g.blockWidth
    supported enough query response claim finished computed checked capacity reference wrong
  have bound := matchingPositions_card_le_on_nearby_disagreements g width (2 ^ suffix.length) coefficientBlocks
    supported positive enough stride responses dummy root log weights response lane group radius near differs
  change fitting.card ≤ (matchingDisagreements g width responses dummy root log source).card + (coefficientBlocks - 1) at bound
  rw [clean, Finset.card_empty, Nat.zero_add] at bound
  omega

/-- A false checked claim in the locally coded branch yields a distinct full table
fitting every actual authenticated draw. -/
theorem alternative_table_on_accepted_draws (g : Geometry) {width : ℕ}
    (leftVars coefficientBlocks : ℕ) [NeZero g.blockWidth] [NeZero coefficientBlocks] [Nonempty (Fin g.rows)]
    (supported : g.height ≤ 26) (positive : 0 < coefficientBlocks) (enough : coefficientBlocks ≤ 2 ^ g.height)
    (stride : g.stride = 2 ^ g.height * g.blockWidth)
    (responses : Responses) (dummy root : Digest) (log : MerkleTreeExtractor.QueryLog Input Digest)
    (weights response claim : List BabyWord) (query : List (QueryPair width))
    (finished : Fin width → BabyBear) (computed : finishResponse leftVars query response = some finished)
    (checked : List.ofFn finished = claim.map babyValue)
    (capacity : 2 ^ ((query.drop leftVars).map queryPairValue).length ≤ coefficientBlocks * g.blockWidth)
    (radius : ℕ) (context : Digest) (heightFits : g.height < 64) {count : ℕ}
    (draw : Fin count → Fin (2 ^ g.height)) (columns : List Column) (world : World)
    (history : List NativeTranscript.Observation) (truthful : ObservationReplay.Agrees world history)
    (visible : (run (verifyDraws g width responses root draw columns) world).run.2.Sublist history)
    (accepted : (run (verifyDraws g width responses root draw columns) world).run.1 = true)
    (recorded : ⟨(context, ⟨g.height, heightFits⟩), ⟨root, log⟩⟩ ∈
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy history).2.checkpoints.checkpoints)
    (safe : ¬CheckpointAvailability.Disagreement NativeBabyBearColumnAuthentication.encoding dummy
      NativeMerkleShapeFamily.shape (NativeRootFamilyHistory.reconstruct
        NativeBabyBearColumnAuthentication.encoding dummy history).2) :
    let suffix := (query.drop leftVars).map queryPairValue
    let domain := NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
      (NativeNTTRoots.babyBearRoot_primitive g.height supported)
    let code := BlockCode.code domain coefficientBlocks g.blockWidth
    let word := snapshotWord g dummy root log
    let source := CommonSource.decode (code : Set (Fin (2 ^ g.height) → Fin g.blockWidth → BabyBear)) radius word
    let reference := fun (lane : Fin width) =>
      StructuredOpening.combine (fun row : Fin g.rows => view weights (lane.val * g.rows + row.val)) source
    (weights, encodeResponses g.height (2 ^ suffix.length) coefficientBlocks g.blockWidth width response) ∈ responses.groups →
    (∃ nearby, CommonSource.RowsIn code nearby ∧ hammingDist word nearby ≤ radius) →
    List.ofFn (finishEncodedResponse domain capacity (FlatMatrixFold.weights suffix) reference) ≠ claim.map babyValue →
    let fitting := matchingPositions g width responses dummy root log
    let select := Function.Embedding.subtype (fun p => p ∈ fitting)
    (coefficientBlocks ≤ fitting.card →
      CommonSource.RowsIn (BlockCode.code (select.trans domain) coefficientBlocks g.blockWidth)
      (fun p => word (select p))) →
    ∃ table : Fin g.rows → Fin coefficientBlocks → Fin g.blockWidth → BabyBear,
      table ≠ (fun r => ResponseCoefficients.decode domain (fun p => source p r)) ∧
      ∀ i r, BlockEncoder.encode domain (table r) (draw i) = word (draw i) r := by
  intro suffix domain code word source reference group near wrong fitting select localCode
  obtain ⟨table, different, fits⟩ := alternative_table_of_locally_coded_false_claim g leftVars coefficientBlocks
    supported positive enough stride responses dummy root log weights response claim query finished computed
    checked capacity radius group near wrong localCode
  have membership := accepted_draws_mem_recorded_matchingPositions g width responses dummy context root heightFits log draw
    columns world history truthful visible accepted recorded safe
  exact ⟨table, different, fun i => fits (draw i) (membership i)⟩

theorem two_matching_disagreements_of_large_false_claim (g : Geometry) {width : ℕ}
    (leftVars coefficientBlocks : ℕ) [NeZero g.blockWidth]
    (supported : g.height ≤ 26) (positive : 0 < coefficientBlocks) (enough : coefficientBlocks ≤ 2 ^ g.height)
    (stride : g.stride = 2 ^ g.height * g.blockWidth)
    (responses : Responses) (dummy root : Digest) (log : MerkleTreeExtractor.QueryLog Input Digest)
    (weights response claim : List BabyWord) (query : List (QueryPair width))
    (finished : Fin width → BabyBear) (computed : finishResponse leftVars query response = some finished)
    (checked : List.ofFn finished = claim.map babyValue)
    (capacity : 2 ^ ((query.drop leftVars).map queryPairValue).length ≤ coefficientBlocks * g.blockWidth)
    (radius : ℕ) :
    let suffix := (query.drop leftVars).map queryPairValue
    let domain := NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
      (NativeNTTRoots.babyBearRoot_primitive g.height supported)
    let code := BlockCode.code domain coefficientBlocks g.blockWidth
    let word := snapshotWord g dummy root log
    let source := CommonSource.decode (code : Set (Fin (2 ^ g.height) → Fin g.blockWidth → BabyBear)) radius word
    let reference := fun (lane : Fin width) =>
      StructuredOpening.combine (fun row : Fin g.rows => view weights (lane.val * g.rows + row.val)) source
    (weights, encodeResponses g.height (2 ^ suffix.length) coefficientBlocks g.blockWidth width response) ∈ responses.groups →
    (∃ nearby, CommonSource.RowsIn code nearby ∧ hammingDist word nearby ≤ radius) →
    List.ofFn (finishEncodedResponse domain capacity (FlatMatrixFold.weights suffix) reference) ≠ claim.map babyValue →
    coefficientBlocks < (matchingPositions g width responses dummy root log).card →
    2 ≤ (matchingDisagreements g width responses dummy root log source).card := by
  intro suffix domain code word source reference group near different large
  obtain ⟨lane, differs⟩ := false_claim_differing_lane leftVars g.height coefficientBlocks g.blockWidth
    supported enough query response claim finished computed checked capacity reference different
  have estimate := matchingPositions_card_le_on_nearby_disagreements g width (2 ^ suffix.length) coefficientBlocks
    supported positive enough stride responses dummy root log weights response lane group radius near differs
  change (matchingPositions g width responses dummy root log).card ≤
    (matchingDisagreements g width responses dummy root log source).card + (coefficientBlocks - 1) at estimate
  omega

/-- At code rate at most one half, the higher-probability branch requires two checked snapshot errors. -/
theorem nearby_false_claim_draw_rate_or_two_matching_disagreements (g : Geometry) {width : ℕ}
    (leftVars coefficientBlocks : ℕ) [NeZero g.blockWidth]
    (supported : g.height ≤ 26) (positive : 0 < coefficientBlocks) (enough : coefficientBlocks ≤ 2 ^ g.height)
    (stride : g.stride = 2 ^ g.height * g.blockWidth)
    (responses : Responses) (dummy root : Digest) (log : MerkleTreeExtractor.QueryLog Input Digest)
    (weights response claim : List BabyWord) (query : List (QueryPair width))
    (finished : Fin width → BabyBear) (computed : finishResponse leftVars query response = some finished)
    (checked : List.ofFn finished = claim.map babyValue)
    (capacity : 2 ^ ((query.drop leftVars).map queryPairValue).length ≤ coefficientBlocks * g.blockWidth)
    (radius : ℕ) :
    let suffix := (query.drop leftVars).map queryPairValue
    let domain := NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
      (NativeNTTRoots.babyBearRoot_primitive g.height supported)
    let code := BlockCode.code domain coefficientBlocks g.blockWidth
    let word := snapshotWord g dummy root log
    let source := CommonSource.decode (code : Set (Fin (2 ^ g.height) → Fin g.blockWidth → BabyBear)) radius word
    let reference := fun (lane : Fin width) =>
      StructuredOpening.combine (fun row : Fin g.rows => view weights (lane.val * g.rows + row.val)) source
    (weights, encodeResponses g.height (2 ^ suffix.length) coefficientBlocks g.blockWidth width response) ∈ responses.groups →
    (∃ nearby, CommonSource.RowsIn code nearby ∧ hammingDist word nearby ≤ radius) →
    List.ofFn (finishEncodedResponse domain capacity (FlatMatrixFold.weights suffix) reference) ≠ claim.map babyValue →
    2 * coefficientBlocks ≤ 2 ^ g.height →
    (((matchingPositions g width responses dummy root log).card : ENNReal) / (2 : ENNReal)^g.height)^128 ≤
      1 / (2 : ENNReal)^128 ∨
    2 ≤ (matchingDisagreements g width responses dummy root log source).card := by
  intro suffix domain code word source reference group near different half
  by_cases large : coefficientBlocks < (matchingPositions g width responses dummy root log).card
  · exact Or.inr (two_matching_disagreements_of_large_false_claim g leftVars coefficientBlocks supported
      positive enough stride responses dummy root log weights response claim query finished computed checked capacity
      radius group near different large)
  · left
    let m := (matchingPositions g width responses dummy root log).card
    have twice : 2 * m ≤ 2 ^ g.height := by dsimp [m]; omega
    have numeric : (m : NNReal) / (2 : NNReal)^g.height ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      rw [one_mul, mul_comm]
      exact_mod_cast twice
    have halfPower : (1 / 2 : NNReal)^128 = 1 / 2^128 := by rw [div_pow, one_pow]
    have powered := ENNReal.coe_le_coe.mpr ((pow_le_pow_left' numeric 128).trans_eq halfPower)
    simpa only [m, ENNReal.coe_pow, ENNReal.coe_natCast, ENNReal.coe_ofNat,
      ENNReal.coe_one, ENNReal.coe_div (by positivity : (2 : NNReal)^g.height ≠ 0),
      ENNReal.coe_div (by positivity : (2 : NNReal)^128 ≠ 0)] using powered

theorem random_lane_eq_at_match (g : Geometry) (width : ℕ)
    (responses : Responses) (dummy root : Digest) (log : MerkleTreeExtractor.QueryLog Input Digest)
    (position : Fin (2 ^ g.height)) (lane : Fin width)
    (member : position ∈ matchingPositions g width responses dummy root log) :
    StructuredOpening.combine (fun row : Fin g.rows => view responses.random (lane.val * g.rows + row.val))
      (snapshotWord g dummy root log) position =
      fun coordinate : Fin g.blockWidth =>
        view responses.test (lane.val * g.stride + position.val * g.blockWidth + coordinate.val) := by
  classical
  have checked := (Finset.mem_filter.mp member).2
  cases available : MerkleAvailability.payloadAt NativeBabyBearColumnAuthentication.encoding dummy log root
      (BinaryTree.SkeletonLeafIndex.perfectEquiv g.height position) with
  | none => simp only [available, Option.elim_none, Bool.false_eq_true] at checked
  | some payload =>
    simp only [available, Option.elim_some] at checked
    funext coordinate
    have tested := ((check_iff g width position.val responses payload.val).mp checked).2
      lane.val lane.isLt coordinate.val coordinate.isLt
    simpa only [StructuredOpening.combine, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      snapshotWord, available, Option.elim_some, dot, ← List.sum_eq_foldl, List.sum_ofFn] using tested.1

/-- The random lanes of the actual checker are codewords on every
subset of matching columns, including a fixed set chosen before the matrix. -/
theorem matching_subset_random_lanes_coded {P : Type} [Fintype P]
    (g : Geometry) (width message coefficientBlocks : ℕ) [NeZero g.blockWidth]
    (supported : g.height ≤ 26) (enough : coefficientBlocks ≤ 2 ^ g.height)
    (stride : g.stride = 2 ^ g.height * g.blockWidth)
    (responses : Responses) (raw : List BabyWord)
    (encoded : responses.test = encodeResponses g.height message coefficientBlocks g.blockWidth width raw)
    (dummy root : Digest) (log : MerkleTreeExtractor.QueryLog Input Digest)
    (positions : P ↪ Fin (2 ^ g.height))
    (matchAll : ∀ i, positions i ∈ matchingPositions g width responses dummy root log) (lane : Fin width) :
    let domain := NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
      (NativeNTTRoots.babyBearRoot_primitive g.height supported)
    StructuredOpening.combine (fun row : Fin g.rows => view responses.random (lane.val * g.rows + row.val))
      (fun i => snapshotWord g dummy root log (positions i)) ∈
        BlockCode.code (positions.trans domain) coefficientBlocks g.blockWidth := by
  intro domain
  let coefficients := responseCoefficients message coefficientBlocks g.blockWidth raw lane.val
  convert BlockEncoder.encode_mem_code (positions.trans domain) coefficients using 1
  funext i c
  have agreement := congrFun (random_lane_eq_at_match g width responses dummy root log (positions i) lane (matchAll i)) c
  rw [encoded, stride, encodeResponses_at, NTTBlockEncoder.encode_eq _ (NativeNTTRoots.babyBearRoot_primitive _ supported) enough] at agreement
  exact agreement

/-- One far random lane suffices for the column loss when test and symbol
widths differ. The computed test lane is in the code for any raw response. -/
theorem matchingPositions_card_le_of_far_random_lane (g : Geometry)
    (width message coefficientBlocks radius : ℕ) [NeZero g.blockWidth]
    (supported : g.height ≤ 26) (enough : coefficientBlocks ≤ 2 ^ g.height)
    (stride : g.stride = 2 ^ g.height * g.blockWidth)
    (responses : Responses) (raw : List BabyWord)
    (encoded : responses.test = encodeResponses g.height message coefficientBlocks g.blockWidth width raw)
    (dummy root : Digest) (log : MerkleTreeExtractor.QueryLog Input Digest) (lane : Fin width) :
    let domain := NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
      (NativeNTTRoots.babyBearRoot_primitive g.height supported)
    let code := BlockCode.code domain coefficientBlocks g.blockWidth
    let randomLane := StructuredOpening.combine
      (fun row : Fin g.rows => view responses.random (lane.val * g.rows + row.val)) (snapshotWord g dummy root log)
    (radius : ℕ∞) < Code.distFromCode randomLane (code : Set (Fin (2 ^ g.height) → Fin g.blockWidth → BabyBear)) →
    (matchingPositions g width responses dummy root log).card ≤ 2 ^ g.height - (radius + 1) := by
  classical
  intro domain code randomLane far
  let claimed := fun (position : Fin (2 ^ g.height)) (coordinate : Fin g.blockWidth) =>
    view responses.test (lane.val * g.stride + position.val * g.blockWidth + coordinate.val)
  have coded : claimed ∈ code := by
    dsimp only [claimed]
    rw [encoded, stride]
    exact encodeResponses_lane_mem_code g.height message coefficientBlocks g.blockWidth width supported enough raw lane
  have distance := ColumnOpening.farResponse_distance
    (code : Set (Fin (2 ^ g.height) → Fin g.blockWidth → BabyBear)) radius randomLane claimed coded far
  let agrees := Finset.univ.filter (fun position => randomLane position = claimed position)
  have cover : matchingPositions g width responses dummy root log ⊆ agrees := by
    intro position member
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      random_lane_eq_at_match g width responses dummy root log position lane member⟩
  have partition := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (2 ^ g.height)))) (p := fun position => randomLane position = claimed position)
  simp only [Finset.card_univ, Fintype.card_fin] at partition
  change agrees.card + hammingDist randomLane claimed = 2 ^ g.height at partition
  exact (Finset.card_le_card cover).trans (by omega)

/-- Matching snapshot columns also pass the scalar extension-field test
that assembles the first block-width random lanes. -/
theorem matchingPositions_card_le_random_distance {K : Type} [Field K] [Algebra BabyBear K] [DecidableEq K]
    (g : Geometry) (width : ℕ) (enoughLanes : g.blockWidth ≤ width)
    (basis : Module.Basis (Fin g.blockWidth) BabyBear K)
    (responses : Responses) (dummy root : Digest) (log : MerkleTreeExtractor.QueryLog Input Digest) :
    let matrix := fun (lane : Fin g.blockWidth) (row : Fin g.rows) =>
      view responses.random (lane.val * g.rows + row.val)
    let randomWord := ProximityOpening.randomWord basis (snapshotWord g dummy root log) matrix
    let claimed := ResponseAssembly.assemble basis (fun lane position coordinate =>
      view responses.test (lane.val * g.stride + position.val * g.blockWidth + coordinate.val))
    (matchingPositions g width responses dummy root log).card ≤
      2 ^ g.height - hammingDist randomWord claimed := by
  classical
  intro matrix randomWord claimed
  let agrees := Finset.univ.filter (fun position => randomWord position = claimed position)
  have cover : matchingPositions g width responses dummy root log ⊆ agrees := by
    intro position member
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    have tests (lane : Fin g.blockWidth) :
        StructuredOpening.combine (matrix lane) (snapshotWord g dummy root log) position =
          fun coordinate => view responses.test (lane.val * g.stride + position.val * g.blockWidth + coordinate.val) :=
      random_lane_eq_at_match g width responses dummy root log position
        ⟨lane.val, lane.isLt.trans_le enoughLanes⟩ member
    change ProximityOpening.randomWord basis (snapshotWord g dummy root log) matrix position = claimed position
    rw [ResponseAssembly.randomWord_eq_assemble]
    simp only [ResponseAssembly.assemble, tests, claimed]
  have partition := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (2 ^ g.height)))) (p := fun position => randomWord position = claimed position)
  simp only [Finset.card_univ, Fintype.card_fin] at partition
  change agrees.card + hammingDist randomWord claimed = 2 ^ g.height at partition
  exact (Finset.card_le_card cover).trans (by omega)

theorem encoded_random_response_mem {K : Type} [Field K] [Algebra BabyBear K]
    (g : Geometry) (width message coefficientBlocks : ℕ)
    (supported : g.height ≤ 26) (enough : coefficientBlocks ≤ 2 ^ g.height)
    (stride : g.stride = 2 ^ g.height * g.blockWidth) (enoughLanes : g.blockWidth ≤ width)
    (basis : Module.Basis (Fin g.blockWidth) BabyBear K) (raw : List BabyWord) :
    let domain := NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
      (NativeNTTRoots.babyBearRoot_primitive g.height supported)
    ResponseAssembly.assemble basis (fun lane position coordinate =>
      view (encodeResponses g.height message coefficientBlocks g.blockWidth width raw)
        (lane.val * g.stride + position.val * g.blockWidth + coordinate.val)) ∈
      ReedSolomon.code (SymbolLift.liftedDomain (K := K) domain) coefficientBlocks := by
  intro domain
  have agreement :
      (fun (lane : Fin g.blockWidth) (position : Fin (2 ^ g.height)) (coordinate : Fin g.blockWidth) =>
        view (encodeResponses g.height message coefficientBlocks g.blockWidth width raw)
          (lane.val * g.stride + position.val * g.blockWidth + coordinate.val)) =
      (fun lane => BlockEncoder.encode domain
        (responseCoefficients message coefficientBlocks g.blockWidth raw lane.val)) := by
    funext lane position coordinate
    rw [stride, ← NTTBlockEncoder.encode_eq _ (NativeNTTRoots.babyBearRoot_primitive _ supported) enough]
    exact encodeResponses_at g.height message coefficientBlocks g.blockWidth width raw
      ⟨lane.val, lane.isLt.trans_le enoughLanes⟩ position coordinate
  rw [agreement]
  exact ResponseAssembly.assemble_encoded_mem basis domain _

theorem matchingPositions_card_le_of_far_random_test {K : Type} [Field K] [Algebra BabyBear K] [DecidableEq K]
    (g : Geometry) (width message coefficientBlocks radius : ℕ)
    (supported : g.height ≤ 26) (enough : coefficientBlocks ≤ 2 ^ g.height)
    (stride : g.stride = 2 ^ g.height * g.blockWidth) (enoughLanes : g.blockWidth ≤ width)
    (basis : Module.Basis (Fin g.blockWidth) BabyBear K)
    (responses : Responses) (raw : List BabyWord)
    (encoded : responses.test = encodeResponses g.height message coefficientBlocks g.blockWidth width raw)
    (dummy root : Digest) (log : MerkleTreeExtractor.QueryLog Input Digest) :
    let domain := NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
      (NativeNTTRoots.babyBearRoot_primitive g.height supported)
    let randomWord := ProximityOpening.randomWord basis (snapshotWord g dummy root log)
      (fun (lane : Fin g.blockWidth) (row : Fin g.rows) =>
        view responses.random (lane.val * g.rows + row.val))
    (∀ candidate ∈ ReedSolomon.code (SymbolLift.liftedDomain (K := K) domain) coefficientBlocks,
      radius < hammingDist randomWord candidate) →
    (matchingPositions g width responses dummy root log).card ≤ 2 ^ g.height - (radius + 1) := by
  intro domain randomWord far
  have rawCoded := encoded_random_response_mem g width message coefficientBlocks supported enough
    stride enoughLanes basis raw
  have coded : ResponseAssembly.assemble basis (fun lane position coordinate =>
      view responses.test (lane.val * g.stride + position.val * g.blockWidth + coordinate.val)) ∈
      ReedSolomon.code (SymbolLift.liftedDomain (K := K) domain) coefficientBlocks := by
    rw [encoded]
    exact rawCoded
  exact (matchingPositions_card_le_random_distance g width enoughLanes basis responses dummy root log).trans
    (Nat.sub_le_sub_left (Nat.succ_le_of_lt (far _ coded)) _)

/-- The batch draws all check against one root snapshot, chosen before
selecting an individual draw or its proof column. -/
theorem accepted_draws_common_snapshot (g : Geometry) (heightFits : g.height < 64)
    (width : ℕ) (responses : Responses) (dummy context root : Digest)
    {count : ℕ} (draw : Fin count → Fin (2 ^ g.height)) (columns : List Column)
    (world : World) (history : List NativeTranscript.Observation) (truthful : ObservationReplay.Agrees world history)
    (observed : (run (verifyDraws g width responses root draw columns) world).run.2.Sublist history)
    (accepted : (run (verifyDraws g width responses root draw columns) world).run.1 = true)
    (input : Input) (offset : ℕ) (values : Input) (positive : values ≠ [])
    (read : NativeTranscript.Observation.output input offset values ∈ history)
    (mentioned : (context, root) ∈ NativeParentLedger.direct input)
    (safe : ¬CheckpointAvailability.Disagreement NativeBabyBearColumnAuthentication.encoding dummy
      NativeMerkleShapeFamily.shape
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy history).2) :
    ∃ log : MerkleTreeExtractor.QueryLog Input Digest,
      ⟨(context, ⟨g.height, heightFits⟩), ⟨root, log⟩⟩ ∈
        (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy history).2.checkpoints.checkpoints ∧
      ∀ i, ∃ column ∈ columns,
        MerkleAvailability.payloadAt NativeBabyBearColumnAuthentication.encoding dummy log root
          (BinaryTree.SkeletonLeafIndex.perfectEquiv g.height (draw i)) = some column.values ∧
        check g width (draw i).val responses column.values.val = true := by
  obtain ⟨log, snapshots⟩ := NativeRootFamilyHistory.direct_snapshot
    NativeBabyBearColumnAuthentication.encoding dummy history input offset values positive read (context, root) mentioned
  have recorded := snapshots ⟨g.height, heightFits⟩
  refine ⟨log, recorded, ?_⟩
  intro i
  obtain ⟨column, member, checked, logged⟩ := verifyDraws_covers g width responses root draw columns world accepted i
  rw [verify_run] at checked logged
  simp only [Bool.and_eq_true] at checked
  refine ⟨column, member, ?_, checked.2⟩
  exact NativeBabyBearColumnAuthentication.accepted_payload_at_recorded_checkpoint dummy context root
    ⟨g.height, heightFits⟩ (draw i) column world history truthful (logged.trans observed)
    checked.1 log recorded safe

theorem accepted_draws_mem_matchingPositions (g : Geometry) (heightFits : g.height < 64)
    (width : ℕ) (responses : Responses) (dummy context root : Digest)
    {count : ℕ} (draw : Fin count → Fin (2 ^ g.height)) (columns : List Column)
    (world : World) (history : List NativeTranscript.Observation) (truthful : ObservationReplay.Agrees world history)
    (observed : (run (verifyDraws g width responses root draw columns) world).run.2.Sublist history)
    (accepted : (run (verifyDraws g width responses root draw columns) world).run.1 = true)
    (input : Input) (offset : ℕ) (values : Input) (positive : values ≠ [])
    (read : NativeTranscript.Observation.output input offset values ∈ history)
    (mentioned : (context, root) ∈ NativeParentLedger.direct input)
    (safe : ¬CheckpointAvailability.Disagreement NativeBabyBearColumnAuthentication.encoding dummy
      NativeMerkleShapeFamily.shape
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy history).2) :
    ∃ log : MerkleTreeExtractor.QueryLog Input Digest,
      ⟨(context, ⟨g.height, heightFits⟩), ⟨root, log⟩⟩ ∈
        (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy history).2.checkpoints.checkpoints ∧
      ∀ i, draw i ∈ matchingPositions g width responses dummy root log := by
  obtain ⟨log, recorded, each⟩ := accepted_draws_common_snapshot g heightFits width responses dummy context root
    draw columns world history truthful observed accepted input offset values positive read mentioned safe
  refine ⟨log, recorded, fun i => ?_⟩
  obtain ⟨column, _, recovered, checked⟩ := each i
  simp only [matchingPositions, Finset.mem_filter, Finset.mem_univ, true_and, recovered, Option.elim_some]
  exact checked

open InputIndexedOracle (law)
open MeasureTheory ProbabilityTheory OracleSpec OracleComp

/-- A root-bearing read in the prechallenge packet fixes the matching set.
The first positive index read then gives the full ordered-sampling loss. -/
theorem conditional_draws_acceptance {S A : Type} (step : S → OracleMachine.Command S A)
    {past : World → NativeTranscript.Execution (S ⊕ A)} (replay : ObservationReplay.Replayable past)
    (world : World) (g : Geometry) (heightFits : g.height < 64)
    (width : ℕ) (responses : Responses) (dummy context root : Digest)
    (transcript : NativeTranscript.Transcript) (label : Input) (domain count : NativeUsizeMessage.Usize)
    (valid : NativeIndexRequest.check domain count = true) (power : domain.val = 2 ^ g.height)
    (selected : CausalStreamExposure.firstRead step (past world).run =
      some (NativePrequeryIndexLaw.requestInput transcript label domain count))
    (input : Input) (offset : ℕ) (values : Input) (positive : values ≠ [])
    (read : NativeTranscript.Observation.output input offset values ∈ (past world).run.2)
    (mentioned : (context, root) ∈ NativeParentLedger.direct input)
    (history : World → List NativeTranscript.Observation) (columns : World → List Column) :
    ∃ log : MerkleTreeExtractor.QueryLog Input Digest,
      ⟨(context, ⟨g.height, heightFits⟩), ⟨root, log⟩⟩ ∈
        (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (past world).run.2).2.checkpoints.checkpoints ∧
      (law[|{other | (past other).run = (past world).run}])
        {other | (NativeIndexFirstReadLaw.values g.height transcript label domain count other).elim False
          (fun draw =>
            (past world).run.2.IsPrefix (history other) ∧
            ObservationReplay.Agrees other (history other) ∧
            (run (verifyDraws g width responses root draw (columns other)) other).run.2.Sublist (history other) ∧
            (run (verifyDraws g width responses root draw (columns other)) other).run.1 = true ∧
            ¬CheckpointAvailability.Disagreement NativeBabyBearColumnAuthentication.encoding dummy
              NativeMerkleShapeFamily.shape
              (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (history other)).2)} ≤
        (((matchingPositions g width responses dummy root log).card : ENNReal) / (2 ^ g.height)) ^ count.val := by
  obtain ⟨log, snapshots⟩ := NativeRootFamilyHistory.direct_snapshot
    NativeBabyBearColumnAuthentication.encoding dummy (past world).run.2 input offset values
      positive read (context, root) mentioned
  let tag : NativeMerkleShapeFamily.Tag := (context, ⟨g.height, heightFits⟩)
  have recorded := snapshots tag.2
  refine ⟨log, recorded, ?_⟩
  let fits := fun draw : Fin count.val → Fin (2 ^ g.height) =>
    ∀ i, draw i ∈ matchingPositions g width responses dummy root log
  refine (measure_mono (t := {other |
    (NativeIndexFirstReadLaw.values g.height transcript label domain count other).elim False fits}) ?_).trans ?_
  · intro other accepted
    cases drawn : NativeIndexFirstReadLaw.values g.height transcript label domain count other with
    | none => simp only [Set.mem_ofPred_eq, drawn, Option.elim_none] at accepted
    | some draw =>
      simp only [Set.mem_ofPred_eq, drawn, Option.elim_some] at accepted ⊢
      obtain ⟨extendsHistory, truthful, observed, ok, safe⟩ := accepted
      have retained : ⟨tag, ⟨root, log⟩⟩ ∈
          (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (history other)).2.checkpoints.checkpoints := by
        obtain ⟨tail, extended⟩ := extendsHistory
        rw [← extended]
        simpa only [NativeRootFamilyHistory.reconstruct, List.foldl_append] using
          NativeRootFamilyHistory.fold_retains NativeBabyBearColumnAuthentication.encoding dummy
            (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (past world).run.2)
            tail tag ⟨root, log⟩ recorded
      intro i
      obtain ⟨column, _, checked, logged⟩ := verifyDraws_covers g width responses root draw (columns other) other ok i
      rw [verify_run] at checked logged
      simp only [Bool.and_eq_true] at checked
      have recovered : MerkleAvailability.payloadAt NativeBabyBearColumnAuthentication.encoding dummy log root
          (BinaryTree.SkeletonLeafIndex.perfectEquiv g.height (draw i)) = some column.values :=
        NativeBabyBearColumnAuthentication.accepted_payload_at_recorded_checkpoint dummy context root
          tag.2 (draw i) column other (history other) truthful (logged.trans observed)
          checked.1 log retained safe
      simp only [matchingPositions, Finset.mem_filter, Finset.mem_univ, true_and, recovered, Option.elim_some]
      exact checked.2
  · rw [NativeIndexFirstReadLaw.conditional_uniform step replay world g.height transcript label domain count
      valid power selected fits]
    simpa only [fits, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using
      (ColumnOpening.probability_all_draws_in (matchingPositions g width responses dummy root log) count.val).le

/-- For the actual batch program, the fixed responses in the first-read
bound are precisely those encoded from the bound raw transcript message. -/
theorem conditional_batch_acceptance {S A : Type} (step : S → OracleMachine.Command S A)
    {past : World → NativeTranscript.Execution (S ⊕ A)} (replay : ObservationReplay.Replayable past)
    (world : World) (g : Geometry) (heightFits : g.height < 64)
    {width : ℕ} (coefficientBlocks leftVars : ℕ) (queries : List (List (QueryPair width)))
    (random : List BabyWord) (raw : RawBatchResponses)
    (assignments : List ℕ) (groups : List (List BabyWord × List BabyWord)) (responses : Responses)
    (grouped : prepareGroups leftVars queries (raw.2.val.map Subtype.val) = some (assignments, groups))
    (prepared : prepareResponses g.height g.columns coefficientBlocks g.blockWidth width
      random raw.1.val groups = some responses)
    (dummy context root : Digest) (parent : NativeTranscript.Transcript)
    (domain count : NativeUsizeMessage.Usize)
    (valid : NativeIndexRequest.check domain count = true) (power : domain.val = 2 ^ g.height)
    (selected : CausalStreamExposure.firstRead step (past world).run =
      some (NativePrequeryIndexLaw.requestInput (bindBatchResponses parent raw) NativeGoldPcsColumns.label domain count))
    (input : Input) (offset : ℕ) (values : Input) (positive : values ≠ [])
    (read : NativeTranscript.Observation.output input offset values ∈ (past world).run.2)
    (mentioned : (context, root) ∈ NativeParentLedger.direct input)
    (history : World → List NativeTranscript.Observation) (columns : World → List Column) :
    let batch := fun other => run (verifyBatch g coefficientBlocks leftVars queries random raw parent
      domain count root (columns other)) other
    ∃ log : MerkleTreeExtractor.QueryLog Input Digest,
      ⟨(context, ⟨g.height, heightFits⟩), ⟨root, log⟩⟩ ∈
        (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (past world).run.2).2.checkpoints.checkpoints ∧
      (law[|{other | (past other).run = (past world).run}])
        {other | (past world).run.2.IsPrefix (history other) ∧
          ObservationReplay.Agrees other (history other) ∧
          (batch other).run.2.Sublist (history other) ∧ (batch other).run.1 = true ∧
          ¬CheckpointAvailability.Disagreement NativeBabyBearColumnAuthentication.encoding dummy
            NativeMerkleShapeFamily.shape
            (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (history other)).2} ≤
        (((matchingPositions g width responses dummy root log).card : ENNReal) / (2 ^ g.height)) ^ count.val := by
  intro batch
  obtain ⟨log, recorded, bound⟩ := conditional_draws_acceptance step replay world g heightFits width responses
    dummy context root (bindBatchResponses parent raw) NativeGoldPcsColumns.label domain count valid power selected
    input offset values positive read mentioned history columns
  refine ⟨log, recorded, (measure_mono ?_).trans bound⟩
  rintro other ⟨extended, truthful, observed, accepted, safe⟩
  obtain ⟨actualAssignments, actualGroups, actualResponses, draw, foundGroups, foundResponses,
    drawn, checked, logged, _, _⟩ := verifyBatch_accepted g coefficientBlocks leftVars queries random raw parent
      domain count root (columns other) other accepted
  rw [grouped] at foundGroups
  obtain ⟨_, sameGroups⟩ := Prod.mk.inj (Option.some.inj foundGroups)
  subst actualGroups
  rw [prepared] at foundResponses
  cases Option.some.inj foundResponses
  simp only [Set.mem_ofPred_eq, drawn, Option.elim_some]
  exact ⟨extended, truthful, logged.trans observed, checked, safe⟩


/-- A bound on the fixed prechallenge matching set yields the corresponding
ordered-sampling bound for acceptance of the actual batch program. -/
theorem conditional_batch_acceptance_cap {S A : Type} (step : S → OracleMachine.Command S A)
    {past : World → NativeTranscript.Execution (S ⊕ A)} (replay : ObservationReplay.Replayable past)
    (world : World) (g : Geometry) (heightFits : g.height < 64)
    {width : ℕ} (coefficientBlocks leftVars : ℕ) (queries : List (List (QueryPair width)))
    (random : List BabyWord) (raw : RawBatchResponses)
    (assignments : List ℕ) (groups : List (List BabyWord × List BabyWord)) (responses : Responses)
    (grouped : prepareGroups leftVars queries (raw.2.val.map Subtype.val) = some (assignments, groups))
    (prepared : prepareResponses g.height g.columns coefficientBlocks g.blockWidth width
      random raw.1.val groups = some responses)
    (dummy context root : Digest) (parent : NativeTranscript.Transcript)
    (domain count : NativeUsizeMessage.Usize)
    (valid : NativeIndexRequest.check domain count = true) (power : domain.val = 2 ^ g.height)
    (selected : CausalStreamExposure.firstRead step (past world).run =
      some (NativePrequeryIndexLaw.requestInput (bindBatchResponses parent raw) NativeGoldPcsColumns.label domain count))
    (input : Input) (offset : ℕ) (values : Input) (positive : values ≠ [])
    (read : NativeTranscript.Observation.output input offset values ∈ (past world).run.2)
    (mentioned : (context, root) ∈ NativeParentLedger.direct input)
    (history : World → List NativeTranscript.Observation) (columns : World → List Column)
    (cap : ℕ)
    (bounded : ∀ log : MerkleTreeExtractor.QueryLog Input Digest,
      ⟨(context, ⟨g.height, heightFits⟩), ⟨root, log⟩⟩ ∈
        (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy
          (past world).run.2).2.checkpoints.checkpoints →
      (matchingPositions g width responses dummy root log).card ≤ cap) :
    let batch := fun other => run (verifyBatch g coefficientBlocks leftVars queries random raw parent
      domain count root (columns other)) other
    (law[|{other | (past other).run = (past world).run}])
      {other | (past world).run.2.IsPrefix (history other) ∧
        ObservationReplay.Agrees other (history other) ∧
        (batch other).run.2.Sublist (history other) ∧ (batch other).run.1 = true ∧
        ¬CheckpointAvailability.Disagreement NativeBabyBearColumnAuthentication.encoding dummy
          NativeMerkleShapeFamily.shape
          (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (history other)).2} ≤
      ((cap : ENNReal) / (2 ^ g.height)) ^ count.val := by
  intro batch
  obtain ⟨log, recorded, bound⟩ := conditional_batch_acceptance step replay world g heightFits
    coefficientBlocks leftVars queries random raw assignments groups responses grouped prepared dummy context root
    parent domain count valid power selected input offset values positive read mentioned history columns
  apply bound.trans
  exact pow_le_pow_left' (ENNReal.div_le_div_right (Nat.cast_le.mpr (bounded log recorded)) _) _

end FormalProof4FHE.HasteBoots.NativeBabyBearColumnChecks
