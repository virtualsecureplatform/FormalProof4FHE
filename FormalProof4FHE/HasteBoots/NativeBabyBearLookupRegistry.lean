module

public import FormalProof4FHE.HasteBoots.NativeBabyBearOpeningLineage
public import FormalProof4FHE.HasteBoots.NativeBabyBearLookupChild
public import FormalProof4FHE.HasteBoots.SharedParentInputView
public import FormalProof4FHE.HasteBoots.ParentBindingsView
public import FormalProof4FHE.HasteBoots.ParentFactorFiber
public import FormalProof4FHE.HasteBoots.NativeBabyBearScalarProbability
public import FormalProof4FHE.HasteBoots.OracleFiberOuterBound
public import FormalProof4FHE.HasteBoots.ClosedByteMachineLogWork
public import FormalProof4FHE.HasteBoots.NativeBabyBearLookupPolynomial
public import FormalProof4FHE.HasteBoots.ClosedByteMachineBabyBearReceiptWork
public import FormalProof4FHE.HasteBoots.ReferenceLowProbability
public import FormalProof4FHE.HasteBoots.SeedOrderRiskBudget
public import FormalProof4FHE.HasteBoots.NativeRootFamilyMaskedRisk
import all Init.Data.String.Defs

@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeBabyBearLookupRegistry

open NativeBabyBearLookupChild (Parameters Data)
open NativeBabyBearLookupPrelude (Request)
open NativeBabyBearColumnChecks (BatchParameters contextInput)
open NativeRootMessage (Digest)
open NativeTranscript (Transcript)
open NativeUsizeMessage (Usize)
open InputIndexedOracle (Input World)
open OracleProgram (Program bind run)

noncomputable section

structure Source where
  parameters : BatchParameters
  root : Digest

abbrev Registry := NativePrefixCodec.Vector Source

def requestValid (sourceCount : ℕ) (request : Request) : Bool := by
  classical
  exact match request.table with
  | [] => false
  | first :: _ =>
    decide (0 < request.logicalLength.val ∧ 0 < request.repetitions ∧ 0 < first.val.length ∧
      request.sourceSlots.length = first.val.length ∧
      request.logicalLength.val + request.table.length - 1 < NativeFields.babyBearModulus ∧
      request.table.length + 1 < NativeFields.babyBearModulus ∧
      (request.table.map Subtype.val).Nodup) &&
    request.table.all (fun row => decide (row.val.length = first.val.length)) &&
    request.sourceSlots.all (fun slot => decide (slot.val < sourceCount))

def geometry (params : Parameters) (helper : BatchParameters) (registry : Registry)
    (requests : NativePrefixCodec.Vector Request) : Bool :=
  match registry.val.head? with
  | none => false
  | some first =>
    let width := first.parameters.width.val
    let sourceVars := first.parameters.numVariables.val
    let dimension := sourceVars + Nat.log2 width
    decide (requests.val ≠ [] ∧ 6 ≤ width ∧ width = 2 ^ Nat.log2 width ∧
      0 < dimension ∧ dimension < 64 ∧ params.dimension.val = dimension ∧
      params.sourceVariables = sourceVars ∧ width = 6 + params.sourcePadding ∧
      helper.numVariables.val = dimension ∧ helper.width.val = 6 + params.helperPadding ∧
      (helper.width.val = width ∨ helper.width.val = 6) ∧
      (requests.val.map Request.repetitions).sum < 2 ^ 64) &&
    registry.val.all (fun source => decide (source.parameters.numVariables.val = sourceVars ∧
      source.parameters.width.val = width)) &&
    requests.val.all (fun request => requestValid registry.val.length request &&
      decide (request.logicalLength.val ≤ 2 ^ dimension))

def proofShape (registry : Registry) (data : Data) (helperOpenings : ℕ) : Bool :=
  let repetitions := (data.requests.val.map Request.repetitions).sum
  decide (data.sourceValues.val.length = registry.val.length ∧ data.roots.val.length = repetitions ∧
    data.helperValues.val.length = repetitions ∧ helperOpenings = repetitions) &&
    (registry.val.zip data.sourceValues.val).all (fun (source, value) =>
      decide (value.val.length = source.parameters.width.val)) &&
    data.requests.val.all (fun request => decide (request.multiplicities.val.length = request.table.length)) &&
    (data.sourceValues.val.zipIdx).all (fun (row, slot) =>
      (data.requests.val.any fun request => request.sourceSlots.any fun original => original.val == slot) ||
        row.val.all (fun word => decide (NativeFieldRepresentation.babyValue word = 0)))

def hashSources : List Source → Program (List NativeCanonicalLookupWire.Source)
  | [] => .pure []
  | source :: rest => .hash (contextInput source.parameters) fun context =>
      bind (hashSources rest) fun later => .pure ((context, source.root) :: later)

theorem hashSources_length (sources : List Source) (world : World) :
    (run (hashSources sources) world).run.1.length = sources.length := by
  induction sources with
  | nil => rfl
  | cons source rest ih =>
    simp only [hashSources, OracleProgram.run_bind, run, ObservationReplay.hash, ObservationReplay.run_bind,
      WriterT.run_mk, CanonicalTranscriptSampler.run_pure, List.length_cons]
    rw [ih]

/-- Coefficient roots under one parameter object all carry the same
context digest, in the verifier's original order. -/
theorem hashSources_uniform (parameters : BatchParameters) (roots : List Digest) (world : World) :
    (run (hashSources (roots.map fun root => ⟨parameters, root⟩)) world).run.1 =
      roots.map (fun root => (InputIndexedOracle.sha512 world (contextInput parameters), root)) := by
  induction roots with
  | nil => rfl
  | cons root rest ih =>
    simp only [List.map_cons, hashSources, OracleProgram.run_bind, run, ObservationReplay.hash,
      ObservationReplay.run_bind, WriterT.run_mk, CanonicalTranscriptSampler.run_pure]
    rw [ih]

def bindingBytes (config : NativeLookupRequestWire.Config) (helper : Digest)
    (sources : NativePrefixCodec.Vector NativeCanonicalLookupWire.Source) : Input :=
  NativeLookupRequestWire.configCodec.encode config ++ NativeUsizeMessage.encode ⟨6, by decide⟩ ++
    NativeByteCodec.digest.encode helper ++ NativeCanonicalLookupWire.sourcesCodec.encode sources

/-- The selected slots are hashed in request order, followed by the
helper context. The binding uses the BabyBear extension degree six. -/
def bindRequests (registry : Registry) (helper : BatchParameters) :
    List NativeLookupRequestWire.Request → Transcript → Program (Option Transcript)
  | [], parent => .pure (some parent)
  | request :: rest, parent =>
    match request.sourceSlots.val.mapM (fun slot => registry.val[slot.val]?) with
    | none => .pure none
    | some selected => bind (hashSources selected) fun keys =>
      if fits : keys.length < 2 ^ 64 then
        .hash (contextInput helper) fun context =>
          let bound := NativeTranscript.appendBytes parent NativeCanonicalLookupWire.label
            (bindingBytes request.config context ⟨keys, fits⟩)
          bindRequests registry helper rest bound
      else .pure none

/-- Open the deferred registry only after all canonical request bindings.
Unused original slots are still included in the registry frame. -/
def prepare (params : Parameters) (helper : BatchParameters) (registry : Registry)
    (data : Data) (helperOpenings : ℕ) (parent : Transcript) :
    Program (Option NativeDeferredOpeningBatch.State) :=
  if geometry params helper registry data.requests then
    match NativeBabyBearLookupChild.wireRequests data.requests with
    | none => .pure none
    | some wire =>
      bind (bindRequests registry helper wire.val (NativeLookupRequestWire.bindRequests parent wire)) fun bound =>
        bound.elim (.pure none) fun next =>
          bind (hashSources registry.val) fun keys =>
            if fits : keys.length < 2 ^ 64 then
              if proofShape registry data helperOpenings then
                let sources : NativePrefixCodec.Vector NativeCanonicalLookupWire.Source := ⟨keys, fits⟩
                .pure (some (NativeDeferredOpeningBatch.initial
                  ⟨sources, NativeCanonicalLookupWire.registry next sources⟩))
              else .pure none
            else .pure none
  else .pure none

def verify (params : Parameters) (helper : BatchParameters) (registry : Registry)
    (data : Data) (parent : Transcript) (helperFuel sourceFuel : ℕ)
    (helpers : List (NativeBabyBearSingleOpening.Responses × List NativeBabyBearColumnAuthentication.Column))
    (openings : List NativeBabyBearBatchTranscript.SourceOpening) : Program (Option Transcript) :=
  bind (prepare params helper registry data helpers.length parent) fun prepared =>
    prepared.elim (.pure none) fun state =>
      NativeBabyBearLookupChild.verify params data state helper helperFuel helpers
        (fun slot => ((registry.val[slot]?).map Source.parameters).getD helper) sourceFuel openings

/-- An accepted registered verifier contains the actual source verifier
run after preflight, the algebra child, and the helper openings. -/
theorem acceptedVerify_sourceRun (params : Parameters) (helper : BatchParameters) (registry : Registry)
    (data : Data) (parent : Transcript) (helperFuel sourceFuel : ℕ)
    (helpers : List (NativeBabyBearSingleOpening.Responses × List NativeBabyBearColumnAuthentication.Column))
    (openings : List NativeBabyBearBatchTranscript.SourceOpening) (world : World) (next : Transcript)
    (accepted : (run (verify params helper registry data parent helperFuel sourceFuel helpers openings) world).run.1 =
      some next) :
    let parameters := fun (slot : ℕ) => ((registry.val[slot]?).map Source.parameters).getD helper
    ∃ state requests finished afterHelpers,
      (run (prepare params helper registry data helpers.length parent) world).run.1 = some state ∧
      NativeBabyBearLookupChild.wireRequests data.requests = some requests ∧
      (run (NativeBabyBearLookupChild.program params data state.parent) world).run.1 = some finished ∧
      (run (NativeBabyBearSingleOpening.verifySharedHelpers helper helperFuel finished.inputs.helperQuery
        (data.requests.val.map Request.repetitions) data.roots.val finished.inputs.helperClaims helpers finished.parent)
        world).run.1 = some afterHelpers ∧
      let source := NativeBabyBearBatchTranscript.verifyLookupSources { state with parent := afterHelpers } parameters
        sourceFuel requests finished.inputs.source.query data.sourceValues openings
      (run source world).run.1 = some next ∧
      (run source world).run.2.Sublist
        (run (verify params helper registry data parent helperFuel sourceFuel helpers openings) world).run.2 ∧
      (run (NativeBabyBearSingleOpening.verifySharedHelpers helper helperFuel finished.inputs.helperQuery
        (data.requests.val.map Request.repetitions) data.roots.val finished.inputs.helperClaims helpers finished.parent)
        world).run.2.Sublist
        (run (verify params helper registry data parent helperFuel sourceFuel helpers openings) world).run.2 ∧
      (run (NativeBabyBearLookupChild.program params data state.parent) world).run.2.Sublist
        (run (verify params helper registry data parent helperFuel sourceFuel helpers openings) world).run.2 := by
  intro parameters
  unfold verify at accepted ⊢
  rw [OracleProgram.run_bind, ObservationReplay.run_bind] at accepted ⊢
  cases prepared : (run (prepare params helper registry data helpers.length parent) world).run.1 with
  | none => simp [prepared, run] at accepted
  | some state =>
    simp only [prepared, Option.elim_some] at accepted ⊢
    unfold NativeBabyBearLookupChild.verify at accepted ⊢
    cases wired : NativeBabyBearLookupChild.wireRequests data.requests with
    | none => simp [wired, run] at accepted
    | some requests =>
      simp only [wired, OracleProgram.run_bind, ObservationReplay.run_bind] at accepted ⊢
      cases executed : (run (NativeBabyBearLookupChild.program params data state.parent) world).run.1 with
      | none => simp [executed, run] at accepted
      | some finished =>
        simp only [executed, Option.elim_some, NativeBabyBearBatchTranscript.verifySharedLookupOpenings,
          OracleProgram.run_bind, ObservationReplay.run_bind] at accepted ⊢
        cases opened : (run (NativeBabyBearSingleOpening.verifySharedHelpers helper helperFuel
          finished.inputs.helperQuery (data.requests.val.map Request.repetitions) data.roots.val
          finished.inputs.helperClaims helpers finished.parent) world).run.1 with
        | none => simp [opened, run] at accepted
        | some afterHelpers =>
          simp only [opened, Option.elim_some] at accepted ⊢
          refine ⟨state, requests, finished, afterHelpers, rfl, rfl, executed, opened, accepted, ?_, ?_, ?_⟩
          · exact ((List.sublist_append_right _ _).trans (List.sublist_append_right _ _)).trans
              (List.sublist_append_right _ _)
          · exact ((List.sublist_append_left _ _).trans (List.sublist_append_right _ _)).trans
              (List.sublist_append_right _ _)
          · exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)

theorem prepare_checked (params : Parameters) (helper : BatchParameters) (registry : Registry)
    (data : Data) (helperOpenings : ℕ) (parent : Transcript) (world : World)
    (state : NativeDeferredOpeningBatch.State)
    (accepted : (run (prepare params helper registry data helperOpenings parent) world).run.1 = some state) :
    geometry params helper registry data.requests = true ∧
      proofShape registry data helperOpenings = true ∧ state.sources.val.length = registry.val.length := by
  by_cases geometryOk : geometry params helper registry data.requests = true
  · cases encoded : NativeBabyBearLookupChild.wireRequests data.requests with
    | none =>
      simp only [prepare, ite_eq_left geometryOk, encoded] at accepted
      contradiction
    | some wire =>
      simp only [prepare, ite_eq_left geometryOk, encoded, OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
      cases bound : (run (bindRequests registry helper wire.val (NativeLookupRequestWire.bindRequests parent wire)) world).run.1 with
      | none =>
        rw [bound] at accepted
        contradiction
      | some next =>
        simp only [bound, Option.elim_some, OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
        split at accepted
        · split at accepted
          · rename_i proofOk
            cases Option.some.inj accepted
            exact ⟨geometryOk, proofOk, hashSources_length registry.val world⟩
          · contradiction
        · contradiction
  · simp only [prepare, ite_eq_right geometryOk] at accepted
    contradiction

/-- A job from the accepted prelude uses original registry slots and
fits the scalar Boolean cube checked by preflight. -/
theorem acceptedPrepare_job_geometry (params : Parameters) (helper : BatchParameters) (registry : Registry)
    (data : Data) (helperOpenings : ℕ) (parent : Transcript) (world : World)
    (state : NativeDeferredOpeningBatch.State) (ready : NativeBabyBearLookupPrelude.Ready)
    (accepted : (run (prepare params helper registry data helperOpenings parent) world).run.1 = some state)
    (sampled : (run (NativeBabyBearLookupPrelude.prepare params.dimension data.requests data.roots params.lookupFuel
      params.equalityFuel (NativeBabyBearLookupChild.forkedBytes data state.parent world)) world).run.1 = some ready)
    (job : NativeBabyBearLookupTerminal.Job) (member : job ∈ ready.jobs) :
    job.logicalLength.val ≤ 2 ^ params.dimension.val ∧
      ∀ slot ∈ job.sourceSlots, ∃ key, state.sources.val[slot.val]? = some key := by
  obtain ⟨geometryOk, _, count⟩ := prepare_checked params helper registry data helperOpenings parent world state accepted
  obtain ⟨request, present, length, slots⟩ := NativeBabyBearLookupPrelude.prepare_job_request params.dimension data.requests
    data.roots params.lookupFuel params.equalityFuel (NativeBabyBearLookupChild.forkedBytes data state.parent world)
    world ready sampled job member
  unfold geometry at geometryOk
  cases head : registry.val.head? with
  | none => rw [head] at geometryOk; contradiction
  | some first =>
    rw [head] at geometryOk
    dsimp only at geometryOk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at geometryOk
    have dimension : params.dimension.val = first.parameters.numVariables.val + Nat.log2 first.parameters.width.val := by
      tauto
    have all : data.requests.val.all (fun item => requestValid registry.val.length item &&
        decide (item.logicalLength.val ≤ 2 ^ (first.parameters.numVariables.val + Nat.log2 first.parameters.width.val))) =
        true := by tauto
    have checked := List.all_eq_true.mp all request present
    simp only [Bool.and_eq_true, decide_eq_true_eq] at checked
    refine ⟨by rw [length, dimension]; exact checked.2, ?_⟩
    intro slot member
    rw [slots] at member
    have valid := checked.1
    unfold requestValid at valid
    split at valid
    · contradiction
    · simp only [Bool.and_eq_true] at valid
      have inside := List.all_eq_true.mp valid.2 slot member
      have bound : slot.val < state.sources.val.length := by
        rw [count]
        exact of_decide_eq_true inside
      exact ⟨state.sources.val[slot.val], List.getElem?_eq_getElem bound⟩

private theorem hashSources_getElem? (sources : List Source) (world : World) (slot : ℕ) :
    ((run (hashSources sources) world).run.1)[slot]? =
      sources[slot]?.map (fun source =>
        (InputIndexedOracle.sha512 world (contextInput source.parameters), source.root)) := by
  induction sources generalizing slot with
  | nil => change ([] : List NativeCanonicalLookupWire.Source)[slot]? = none; simp
  | cons source rest ih =>
    cases slot with
    | zero =>
      simp only [hashSources, OracleProgram.run_bind, run, ObservationReplay.hash, ObservationReplay.run_bind,
        WriterT.run_mk, CanonicalTranscriptSampler.run_pure, List.getElem?_cons_zero, Option.map_some]
    | succ slot =>
      simpa only [hashSources, OracleProgram.run_bind, run, ObservationReplay.hash, ObservationReplay.run_bind,
        WriterT.run_mk, CanonicalTranscriptSampler.run_pure, List.getElem?_cons_succ] using ih slot

/-- Successful preflight computes the same full keys used later to
recognize aliases during source claim collection. -/
theorem prepare_sourceContextCoherent (params : Parameters) (helper : BatchParameters) (registry : Registry)
    (data : Data) (helperOpenings : ℕ) (parent : Transcript) (world : World)
    (state : NativeDeferredOpeningBatch.State)
    (accepted : (run (prepare params helper registry data helperOpenings parent) world).run.1 = some state) :
    NativeBabyBearBatchTranscript.SourceContextCoherent
      (fun slot => ((registry.val[slot]?).map Source.parameters).getD helper) world state := by
  unfold prepare at accepted
  split at accepted
  · split at accepted
    · contradiction
    next wire encoded =>
      simp only [OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
      let bound := NativeLookupRequestWire.bindRequests parent wire
      change (run (((run (bindRequests registry helper wire.val bound) world).run.1).elim (.pure none) _) world).run.1 =
        some state at accepted
      cases binding : (run (bindRequests registry helper wire.val bound) world).run.1 with
      | none => rw [binding] at accepted; contradiction
      | some next =>
        simp only [binding, Option.elim_some, OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
        split at accepted
        · split at accepted
          · cases Option.some.inj accepted
            intro slot key located
            change ((run (hashSources registry.val) world).run.1)[slot]? = some key at located
            rw [hashSources_getElem?] at located
            cases original : registry.val[slot]? with
            | none => simp [original] at located
            | some source =>
              simp only [original, Option.map_some, Option.some.injEq] at located
              rw [← located]
              simp [original]
          · contradiction
        · contradiction
  · contradiction

open NativeBabyBearSingleIndexCut (ColumnKeyBudget)
open NativeTranscript (Observation)

private theorem hashSources_noOutput (sources : List Source) (world : World)
    (input : Input) (offset : ℕ) (bytes : Input) :
    Observation.output input offset bytes ∉ (run (hashSources sources) world).run.2 := by
  induction sources with
  | nil => exact List.not_mem_nil
  | cons source rest ih =>
    simpa only [hashSources, OracleProgram.run_bind, run, ObservationReplay.hash, ObservationReplay.run_bind,
      WriterT.run_mk, CanonicalTranscriptSampler.run_pure, List.append_nil, List.singleton_append, List.mem_cons, reduceCtorEq,
      false_or] using ih

theorem hashSources_columnKeyBudget (sources : List Source) (world : World) :
    ColumnKeyBudget (hashSources sources) world 0 := by
  refine ⟨∅, by simp, ?_⟩
  intro input quote offset bytes parsed positive observed
  exact (hashSources_noOutput sources world input offset bytes observed).elim

private theorem bindRequests_noOutput (registry : Registry) (helper : BatchParameters)
    (requests : List NativeLookupRequestWire.Request) (before : Transcript) (world : World)
    (input : Input) (offset : ℕ) (bytes : Input) :
    Observation.output input offset bytes ∉ (run (bindRequests registry helper requests before) world).run.2 := by
  induction requests generalizing before with
  | nil => exact List.not_mem_nil
  | cons request rest ih =>
    unfold bindRequests
    split
    · exact List.not_mem_nil
    next selected _ =>
      rw [OracleProgram.run_bind, ObservationReplay.run_bind, List.mem_append]
      apply not_or.mpr
      refine ⟨hashSources_noOutput selected world input offset bytes, ?_⟩
      split
      · simpa only [run, ObservationReplay.hash, ObservationReplay.run_bind, WriterT.run_mk, List.singleton_append,
          List.mem_cons, reduceCtorEq, false_or] using ih _
      · exact List.not_mem_nil

theorem bindRequests_columnKeyBudget (registry : Registry) (helper : BatchParameters)
    (requests : List NativeLookupRequestWire.Request) (parent : Transcript) (world : World) :
    ColumnKeyBudget (bindRequests registry helper requests parent) world 0 := by
  refine ⟨∅, by simp, ?_⟩
  intro input _ offset bytes _ _ observed
  exact (bindRequests_noOutput registry helper requests parent world input offset bytes observed).elim

theorem prepare_noOutput (params : Parameters) (helper : BatchParameters) (registry : Registry)
    (data : Data) (helperOpenings : ℕ) (parent : Transcript) (world : World)
    (input : Input) (offset : ℕ) (bytes : Input) :
    Observation.output input offset bytes ∉ (run (prepare params helper registry data helperOpenings parent) world).run.2 := by
  unfold prepare
  split
  · split
    · exact List.not_mem_nil
    next wire _ =>
      rw [OracleProgram.run_bind, ObservationReplay.run_bind, List.mem_append]
      apply not_or.mpr
      refine ⟨bindRequests_noOutput registry helper wire.val (NativeLookupRequestWire.bindRequests parent wire) world input offset bytes, ?_⟩
      cases (run (bindRequests registry helper wire.val (NativeLookupRequestWire.bindRequests parent wire)) world).run.1 with
      | none => exact List.not_mem_nil
      | some next =>
        rw [Option.elim_some, OracleProgram.run_bind, ObservationReplay.run_bind, List.mem_append]
        apply not_or.mpr
        refine ⟨hashSources_noOutput registry.val world input offset bytes, ?_⟩
        split
        · split <;> exact List.not_mem_nil
        · exact List.not_mem_nil
  · exact List.not_mem_nil

theorem prepare_columnKeyBudget (params : Parameters) (helper : BatchParameters) (registry : Registry)
    (data : Data) (helperOpenings : ℕ) (parent : Transcript) (world : World) :
    ColumnKeyBudget (prepare params helper registry data helperOpenings parent) world 0 := by
  refine ⟨∅, by simp, ?_⟩
  intro input _ offset bytes _ _ observed
  exact (prepare_noOutput params helper registry data helperOpenings parent world input offset bytes observed).elim


/-- Framing bounds for the request list, each context binding, and the registry. -/
private theorem bindingSelection_length {A B : Type} (read : A → Option B) (items : List A)
    (selected : List B) (found : items.mapM read = some selected) :
    selected.length = items.length := by
  induction items generalizing selected with
  | nil =>
    cases Option.some.inj found
    rfl
  | cons item rest ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind] at found
    obtain ⟨value, _, computed⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨tail, named, built⟩ := Option.bind_eq_some_iff.mp computed
    change some (value :: tail) = some selected at built
    cases Option.some.inj built
    simp only [List.length_cons, ih tail named]

structure PrepareFramesFit (data : Data) (registry : Registry) : Prop where
  requests : ∀ requests : NativePrefixCodec.Vector NativeLookupRequestWire.Request,
    NativeBabyBearLookupChild.wireRequests data.requests = some requests →
    (NativeLookupRequestWire.requestsCodec.encode requests).length < TranscriptFrame.lengthLimit
  binding : ∀ requests : NativePrefixCodec.Vector NativeLookupRequestWire.Request,
    NativeBabyBearLookupChild.wireRequests data.requests = some requests →
    ∀ wire ∈ requests.val, ∀ context (sources : NativePrefixCodec.Vector NativeCanonicalLookupWire.Source),
      sources.val.length = wire.sourceSlots.val.length →
      (bindingBytes wire.config context sources).length < TranscriptFrame.lengthLimit
  registry : ∀ sources : NativePrefixCodec.Vector NativeCanonicalLookupWire.Source,
    sources.val.length = registry.val.length →
    (NativeCanonicalLookupWire.sourcesCodec.encode sources).length < TranscriptFrame.lengthLimit

private theorem bindRequests_frames (registry : Registry) (helper : BatchParameters)
    (requests : List NativeLookupRequestWire.Request) (parent next : Transcript) (world : World)
    (fits : ∀ wire ∈ requests, ∀ context (sources : NativePrefixCodec.Vector NativeCanonicalLookupWire.Source),
      sources.val.length = wire.sourceSlots.val.length →
      (bindingBytes wire.config context sources).length < TranscriptFrame.lengthLimit)
    (accepted : (run (bindRequests registry helper requests parent) world).run.1 = some next) :
    ∃ suffix : List TranscriptFrame.Frame,
      (∀ frame ∈ suffix, TranscriptFrame.Valid frame) ∧
      next.input = parent.input ++ TranscriptFrame.encodeMany suffix ∧ next.profile = parent.profile ∧
      ∀ frame ∈ suffix, frame.kind = 1 ∧ frame.label = NativeCanonicalLookupWire.label := by
  induction requests generalizing parent with
  | nil =>
    change some parent = some next at accepted
    cases Option.some.inj accepted
    exact ⟨[], by simp, by simp [TranscriptFrame.encodeMany], rfl, by simp⟩
  | cons request rest ih =>
    unfold bindRequests at accepted
    split at accepted
    · contradiction
    next selected selectedAt =>
      simp only [OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
      split at accepted
      · rename_i size
        let keys := (run (hashSources selected) world).run.1
        let context := InputIndexedOracle.sha512 world (contextInput helper)
        let bound := NativeTranscript.appendBytes parent NativeCanonicalLookupWire.label
          (bindingBytes request.config context ⟨keys, size⟩)
        change (run (bindRequests registry helper rest bound) world).run.1 = some next at accepted
        obtain ⟨suffix, valid, encoded, profile, labels⟩ :=
          ih bound (fun item present => fits item (List.mem_cons_of_mem _ present)) accepted
        let frame : TranscriptFrame.Frame := ⟨1, NativeCanonicalLookupWire.label,
          bindingBytes request.config context ⟨keys, size⟩⟩
        refine ⟨frame :: suffix, ?_, ?_, profile, ?_⟩
        · intro entry member
          rcases List.mem_cons.mp member with rfl | later
          · exact ⟨by change NativeCanonicalLookupWire.label.length < _; decide +kernel,
              fits request List.mem_cons_self _ _
                ((hashSources_length selected world).trans (bindingSelection_length _ _ _ selectedAt))⟩
          · exact valid entry later
        · rw [encoded]
          simp only [bound, frame, NativeTranscript.appendBytes, NativeTranscript.absorb,
            TranscriptFrame.encodeMany, List.append_assoc]
        · intro entry member
          rcases List.mem_cons.mp member with rfl | later
          · exact ⟨rfl, rfl⟩
          · exact labels entry later
      · contradiction

private theorem bindRequests_extends (registry : Registry) (helper : BatchParameters)
    (requests : List NativeLookupRequestWire.Request) (parent next : Transcript) (world : World)
    (fits : ∀ wire ∈ requests, ∀ context (sources : NativePrefixCodec.Vector NativeCanonicalLookupWire.Source),
      sources.val.length = wire.sourceSlots.val.length →
      (bindingBytes wire.config context sources).length < TranscriptFrame.lengthLimit)
    (accepted : (run (bindRequests registry helper requests parent) world).run.1 = some next) :
    NativeTranscriptExtension.Extends parent next := by
  obtain ⟨frames, valid, encoded, profile, _⟩ :=
    bindRequests_frames registry helper requests parent next world fits accepted
  exact ⟨frames, valid, encoded, profile⟩

private theorem prepare_registry_origin (params : Parameters) (helper : BatchParameters) (registry : Registry)
    (data : Data) (helperOpenings : ℕ) (parent : Transcript) (world : World)
    (state : NativeDeferredOpeningBatch.State) (fits : PrepareFramesFit data registry)
    (accepted : (run (prepare params helper registry data helperOpenings parent) world).run.1 = some state) :
    ∃ before wire, NativeBabyBearLookupChild.wireRequests data.requests = some wire ∧
      (run (bindRequests registry helper wire.val (NativeLookupRequestWire.bindRequests parent wire)) world).run.1 =
        some before ∧
      NativeTranscriptExtension.Extends parent before ∧ state.parent = NativeCanonicalLookupWire.registry before state.sources ∧
      (NativeCanonicalLookupWire.sourcesCodec.encode state.sources).length < TranscriptFrame.lengthLimit := by
  unfold prepare at accepted
  split at accepted
  · split at accepted
    · contradiction
    next wire encoded =>
      simp only [OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
      let bound := NativeLookupRequestWire.bindRequests parent wire
      change (run (((run (bindRequests registry helper wire.val bound) world).run.1).elim (.pure none) _) world).run.1 =
        some state at accepted
      cases boundResult : (run (bindRequests registry helper wire.val bound) world).run.1 with
      | none => rw [boundResult] at accepted; contradiction
      | some next =>
        simp only [boundResult, Option.elim_some, OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
        split at accepted
        · rename_i size
          split at accepted
          · cases Option.some.inj accepted
            refine ⟨next, wire, encoded, boundResult, ?_, rfl, fits.registry _ (hashSources_length registry.val world)⟩
            exact (NativeTranscriptExtension.absorb parent 1 NativeLookupRequestWire.requestsLabel _
              ⟨by change NativeLookupRequestWire.requestsLabel.length < _; decide +kernel, fits.requests wire encoded⟩).trans
              (bindRequests_extends registry helper wire.val bound next world (fits.binding wire encoded) boundResult)
          · contradiction
        · contradiction
  · contradiction


theorem prepare_extends (params : Parameters) (helper : BatchParameters) (registry : Registry)
    (data : Data) (helperOpenings : ℕ) (parent : Transcript) (world : World)
    (state : NativeDeferredOpeningBatch.State) (fits : PrepareFramesFit data registry)
    (accepted : (run (prepare params helper registry data helperOpenings parent) world).run.1 = some state) :
    NativeTranscriptExtension.Extends parent state.parent := by
  obtain ⟨before, _, _, _, extended, bound, size⟩ :=
    prepare_registry_origin params helper registry data helperOpenings parent world state fits accepted
  rw [bound]
  exact extended.trans (NativeTranscriptExtension.absorb before 1 NativeCanonicalLookupWire.registryLabel _
    ⟨by change NativeCanonicalLookupWire.registryLabel.length < _; decide +kernel, size⟩)

open NativeRootExtensionMentions (ExtendsWithoutKeySwitch) in
/-- Accepted registry preflight appends request and registry frames,
including the canonical bindings for every reached request. -/
theorem prepare_withoutKeySwitch (params : Parameters) (helper : BatchParameters) (registry : Registry)
    (data : Data) (helperOpenings : ℕ) (parent : Transcript) (world : World)
    (state : NativeDeferredOpeningBatch.State) (fits : PrepareFramesFit data registry)
    (accepted : (run (prepare params helper registry data helperOpenings parent) world).run.1 = some state) :
    ExtendsWithoutKeySwitch parent state.parent := by
  obtain ⟨before, wire, encoded, boundResult, _, bound, size⟩ :=
    prepare_registry_origin params helper registry data helperOpenings parent world state fits accepted
  let requested := NativeLookupRequestWire.bindRequests parent wire
  have first : ExtendsWithoutKeySwitch parent requested :=
    ExtendsWithoutKeySwitch.absorb parent ⟨1, NativeLookupRequestWire.requestsLabel, _⟩
      ⟨by change NativeLookupRequestWire.requestsLabel.length < _; decide +kernel, fits.requests wire encoded⟩
      (fun same => (by decide +kernel :
        NativeLookupRequestWire.requestsLabel ≠ NativeBabyBearKeySwitchBinding.label) same.2)
  obtain ⟨frames, valid, bytes, profile, labels⟩ :=
    bindRequests_frames registry helper wire.val requested before world (fits.binding wire encoded) boundResult
  have bindings : ExtendsWithoutKeySwitch requested before := by
    refine ⟨frames, valid, bytes, profile, ?_⟩
    intro frame member same
    exact (by decide +kernel : NativeCanonicalLookupWire.label ≠ NativeBabyBearKeySwitchBinding.label)
      ((labels frame member).2.symm.trans same.2)
  rw [bound]
  exact (first.trans bindings).trans
    (ExtendsWithoutKeySwitch.absorb before ⟨1, NativeCanonicalLookupWire.registryLabel, _⟩
      ⟨by change NativeCanonicalLookupWire.registryLabel.length < _; decide +kernel, size⟩
      (fun same => (by decide +kernel :
        NativeCanonicalLookupWire.registryLabel ≠ NativeBabyBearKeySwitchBinding.label) same.2))

open NativeRootExtensionMentions (ExtendsWithoutKeySwitch) in
/-- Successful registered comparison reaches the actual helper openings
without changing the latest key-switch statement. -/
theorem acceptedVerify_helperParent_withoutKeySwitch
    (params : Parameters) (helper : BatchParameters) (registry : Registry)
    (data : Data) (parent : Transcript) (helperFuel sourceFuel : ℕ)
    (helpers : List (NativeBabyBearSingleOpening.Responses × List NativeBabyBearColumnAuthentication.Column))
    (openings : List NativeBabyBearBatchTranscript.SourceOpening) (world : World) (next : Transcript)
    (prepareFits : PrepareFramesFit data registry)
    (groupFits : (NativeBabyBearLookupChild.grouped data.requests).length < TranscriptFrame.lengthLimit)
    (flatFits : (NativeBabyBearColumnAuthentication.rowCodec.encode
      ⟨NativeBabyBearLookupChild.multiplicities data.requests, data.flatFits⟩).length < TranscriptFrame.lengthLimit)
    (accepted : (run (verify params helper registry data parent helperFuel sourceFuel helpers openings) world).run.1 =
      some next) :
    ∃ (finished : NativeBabyBearLookupChild.Finished params) (afterHelpers : Transcript),
      ExtendsWithoutKeySwitch parent finished.parent ∧
      (run (NativeBabyBearSingleOpening.verifySharedHelpers helper helperFuel finished.inputs.helperQuery
        (data.requests.val.map Request.repetitions) data.roots.val finished.inputs.helperClaims helpers finished.parent)
        world).run.1 = some afterHelpers := by
  obtain ⟨state, _, finished, afterHelpers, prepared, _, childDone, helperDone, _, _, _, _⟩ :=
    acceptedVerify_sourceRun params helper registry data parent helperFuel sourceFuel helpers openings world next accepted
  have preflight := prepare_withoutKeySwitch params helper registry data helpers.length parent world
    state prepareFits prepared
  have child := NativeBabyBearLookupChild.program_withoutKeySwitch params data state.parent world finished
    groupFits flatFits childDone
  exact ⟨finished, afterHelpers, preflight.trans child, helperDone⟩

open NativeRootExtensionMentions (ExtendsWithoutKeySwitch) in
/-- The same strict adjacent-frame parser used by the shared lookup
recovers the actual BabyBear registry vector in original slot order. -/
theorem acceptedPrepare_fork_registry (params : Parameters) (helper : BatchParameters) (registry : Registry)
    (data : Data) (helperOpenings : ℕ) (parent : Transcript) (world : World)
    (state : NativeDeferredOpeningBatch.State) (fits : PrepareFramesFit data registry)
    (framed : NativeTranscriptFraming.Framed parent)
    (groupFits : (NativeBabyBearLookupChild.grouped data.requests).length < TranscriptFrame.lengthLimit)
    (flatFits : (NativeBabyBearColumnAuthentication.rowCodec.encode
      ⟨NativeBabyBearLookupChild.multiplicities data.requests, data.flatFits⟩).length < TranscriptFrame.lengthLimit)
    (accepted : (run (prepare params helper registry data helperOpenings parent) world).run.1 = some state) :
    ∃ view : SharedParentInputView.View,
      SharedParentInputView.parse (NativeBabyBearLookupChild.forkSeedInput data state.parent) = some view ∧
      view.sources = state.sources := by
  obtain ⟨before, _, _, _, extended, registered, size⟩ :=
    prepare_registry_origin params helper registry data helperOpenings parent world state fits accepted
  obtain ⟨frames, bytes, valid⟩ := NativeTranscriptFraming.of_extension framed extended
  let flat := NativeBabyBearColumnAuthentication.rowCodec.encode
    ⟨NativeBabyBearLookupChild.multiplicities data.requests, data.flatFits⟩
  let view : SharedParentInputView.View := ⟨frames, state.sources, NativeBabyBearLookupChild.grouped data.requests, flat⟩
  have seedBytes : NativeBabyBearLookupChild.forkSeedInput data state.parent = TranscriptFrame.encodeMany view.frames := by
    simp only [NativeBabyBearLookupChild.forkSeedInput, NativeBabyBearLookupChild.prepareParent,
      NativeForkAncestry.seedInput, NativeTranscript.requestInput, NativeTranscript.appendBytes, NativeTranscript.absorb,
      registered, NativeCanonicalLookupWire.registry_input, bytes, view, SharedParentInputView.View.frames,
      SingleOpeningExposure.encodeMany_append, TranscriptFrame.encodeMany, SharedParentInputView.registryFrame,
      SharedParentInputView.groupedFrame, SharedParentInputView.flatFrame, SharedParentInputView.forkFrame,
      SharedParentInputView.requestFrame, flat, List.append_nil, List.append_assoc]
  exact ⟨view, seedBytes.symm ▸ SharedParentInputView.parse_native view
    (SharedParentInputView.valid view valid size groupFits flatFits), rfl⟩

/-- Recover the last request frame immediately before the canonical
binding suffix. The suffix may contain either extension's binding payload. -/
def readForkRequests : List TranscriptFrame.Frame → Option (NativePrefixCodec.Vector NativeLookupRequestWire.Request)
  | [] => none
  | frame :: earlier =>
    if frame.kind = 1 ∧ frame.label = NativeCanonicalLookupWire.label then readForkRequests earlier
    else (ParentBindingsView.readRequest frame earlier).map (fun view => view.requests)

private theorem readForkRequests_native (before bindings : List TranscriptFrame.Frame)
    (wire : NativePrefixCodec.Vector NativeLookupRequestWire.Request)
    (labels : ∀ frame ∈ bindings, frame.kind = 1 ∧ frame.label = NativeCanonicalLookupWire.label) :
    readForkRequests (bindings ++ ParentBindingsView.requestFrame wire :: before.reverse) = some wire := by
  induction bindings with
  | nil =>
    have different : ¬((ParentBindingsView.requestFrame wire).kind = 1 ∧
        (ParentBindingsView.requestFrame wire).label = NativeCanonicalLookupWire.label) :=
      fun named => ParentBindingsView.labels_apart named.2
    simp only [List.nil_append, readForkRequests, ite_eq_right different,
      ParentBindingsView.readRequest_native, Option.map_some]
  | cons frame rest ih =>
    rw [List.cons_append, readForkRequests, ite_eq_left (labels frame List.mem_cons_self)]
    exact ih (fun entry member => labels entry (List.mem_cons_of_mem _ member))

/-- The accepted fork packet retains the ordered wire requests and
multiplicity bytes that reconstruct the actual lookup schedule. -/
theorem acceptedPrepare_fork_requests (params : Parameters) (helper : BatchParameters) (registry : Registry)
    (data : Data) (helperOpenings : ℕ) (parent : Transcript) (world : World)
    (state : NativeDeferredOpeningBatch.State) (fits : PrepareFramesFit data registry)
    (framed : NativeTranscriptFraming.Framed parent)
    (groupFits : (NativeBabyBearLookupChild.grouped data.requests).length < TranscriptFrame.lengthLimit)
    (flatFits : (NativeBabyBearColumnAuthentication.rowCodec.encode
      ⟨NativeBabyBearLookupChild.multiplicities data.requests, data.flatFits⟩).length < TranscriptFrame.lengthLimit)
    (accepted : (run (prepare params helper registry data helperOpenings parent) world).run.1 = some state) :
    ∃ view : SharedParentInputView.View, ∃ wire,
      SharedParentInputView.parse (NativeBabyBearLookupChild.forkSeedInput data state.parent) = some view ∧
      view.sources = state.sources ∧ view.grouped = NativeBabyBearLookupChild.grouped data.requests ∧
      readForkRequests view.before.reverse = some wire ∧ NativeBabyBearLookupChild.wireRequests data.requests = some wire := by
  obtain ⟨before, wire, encoded, bound, _, registered, size⟩ :=
    prepare_registry_origin params helper registry data helperOpenings parent world state fits accepted
  obtain ⟨bindings, valid, boundBytes, _, labels⟩ :=
    bindRequests_frames registry helper wire.val (NativeLookupRequestWire.bindRequests parent wire) before world
      (fits.binding wire encoded) bound
  obtain ⟨frames, bytes, framed⟩ := framed
  let request := ParentBindingsView.requestFrame wire
  let parentFrames := (frames ++ [request]) ++ bindings
  have encodedBefore : before.input = TranscriptFrame.encodeMany parentFrames := by
    rw [boundBytes, SingleOpeningExposure.encodeMany_append, SingleOpeningExposure.encodeMany_append]
    simp only [NativeLookupRequestWire.bindRequests, NativeTranscript.appendBytes, NativeTranscript.absorb,
      bytes, request, ParentBindingsView.requestFrame, TranscriptFrame.encodeMany, List.append_nil]
  have validBefore : ∀ frame ∈ parentFrames, TranscriptFrame.Valid frame := by
    intro frame member
    rcases List.mem_append.mp member with earlier | binding
    · rcases List.mem_append.mp earlier with old | req
      · exact framed frame old
      · cases List.mem_singleton.mp req
        exact ⟨by change NativeLookupRequestWire.requestsLabel.length < _; decide +kernel, fits.requests wire encoded⟩
    · exact valid frame binding
  let flat := NativeBabyBearColumnAuthentication.rowCodec.encode
    ⟨NativeBabyBearLookupChild.multiplicities data.requests, data.flatFits⟩
  let view : SharedParentInputView.View := ⟨parentFrames, state.sources, NativeBabyBearLookupChild.grouped data.requests, flat⟩
  have seedBytes : NativeBabyBearLookupChild.forkSeedInput data state.parent = TranscriptFrame.encodeMany view.frames := by
    simp only [NativeBabyBearLookupChild.forkSeedInput, NativeBabyBearLookupChild.prepareParent,
      NativeForkAncestry.seedInput, NativeTranscript.requestInput, NativeTranscript.appendBytes, NativeTranscript.absorb,
      registered, NativeCanonicalLookupWire.registry_input, encodedBefore, view, SharedParentInputView.View.frames,
      SingleOpeningExposure.encodeMany_append, TranscriptFrame.encodeMany, SharedParentInputView.registryFrame,
      SharedParentInputView.groupedFrame, SharedParentInputView.flatFrame, SharedParentInputView.forkFrame,
      SharedParentInputView.requestFrame, flat, List.append_nil, List.append_assoc]
  refine ⟨view, wire, seedBytes.symm ▸ SharedParentInputView.parse_native view
    (SharedParentInputView.valid view validBefore size groupFits flatFits), rfl, rfl, ?_, encoded⟩
  change readForkRequests parentFrames.reverse = some wire
  simp only [parentFrames, List.reverse_append, List.reverse_cons,
    List.singleton_append, List.append_assoc]
  exact readForkRequests_native frames bindings.reverse wire (fun frame member => labels frame (List.mem_reverse.mp member))

theorem fork_requests_eq (left right : Data) (leftView rightView : SharedParentInputView.View)
    (viewEq : leftView = rightView)
    (leftWire rightWire : NativePrefixCodec.Vector NativeLookupRequestWire.Request)
    (leftParsed : readForkRequests leftView.before.reverse = some leftWire)
    (rightParsed : readForkRequests rightView.before.reverse = some rightWire)
    (leftGrouped : leftView.grouped = NativeBabyBearLookupChild.grouped left.requests)
    (rightGrouped : rightView.grouped = NativeBabyBearLookupChild.grouped right.requests)
    (leftEncoded : NativeBabyBearLookupChild.wireRequests left.requests = some leftWire)
    (rightEncoded : NativeBabyBearLookupChild.wireRequests right.requests = some rightWire) :
    left.requests = right.requests := by
  subst rightView
  have same := Option.some.inj (leftParsed.symm.trans rightParsed)
  subst rightWire
  exact NativeBabyBearLookupChild.requests_eq_of_wire_and_grouped left.requests right.requests leftWire
    leftEncoded rightEncoded (leftGrouped.symm.trans rightGrouped)

/-- An actual fork read quoted by the scalar challenge names that
parent in the pre-read history outside the seed-order event. -/
theorem fork_named_at_scalar_first {A : Type} (ambient : Program A) (world : World)
    (input seed : Input) (first : ProgramFirstStreamRead.First ambient world input)
    (frames : List TranscriptFrame.Frame) (parsed : NativeParentInputView.parseParent seed = some frames)
    (logged : NativeTranscript.Observation.output seed 0 (InputIndexedOracle.bytes world seed 0 64) ∈
      (run ambient world).run.2)
    (quoted : NativeChildSeedView.quote input = some (InputIndexedOracle.block world seed 0 64))
    (safe : ¬ SeedQuoteOrder.Bad OracleProgramMachine.step ambient world) :
    seed ∈ ParentSeedCandidates.inputs (OracleProgram.runPrefix first.position ambient world).run.2 := by
  have positive (key : Input) (offset count : ℕ) (nonzero : 0 < count) :
      InputIndexedOracle.bytes world key offset count ≠ [] := by
    apply List.length_pos_iff.mp
    rw [InputIndexedOracle.bytes_length]
    exact nonzero
  obtain ⟨index, exposed⟩ := NativeSeedAncestry.first_of_read (run ambient world).run.2 seed 0 _
    (positive seed 0 64 (by decide)) (by decide) logged
  obtain ⟨fuel, completed⟩ := OracleProgramMachine.complete ambient world
  have logs := congrArg Prod.snd completed
  have candidate : NativeChildSeedView.candidate (.output input first.offset
      (InputIndexedOracle.bytes world input first.offset first.count)) =
      some (InputIndexedOracle.block world seed 0 64) := by
    simp only [NativeChildSeedView.candidate, ite_eq_right (positive input first.offset first.count first.positive), quoted]
  have earlier := SeedQuoteOrder.observation_order OracleProgramMachine.step fuel ambient world safe seed index first.position _
    (by rw [logs]; exact exposed) (by rw [logs]; exact first.outputAt) candidate
  obtain ⟨before, entry, after, split, length, _, hit⟩ := (OracleFirstExposure.locate_some _ _ index).mp exposed
  have entryAt : (run ambient world).run.2[index]? = some entry := by
    rw [split, ← length, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
  have inPrefix : (OracleProgram.runPrefix first.position ambient world).run.2[index]? = some entry := by
    rw [first.history, List.getElem?_take_of_lt earlier]
    exact entryAt
  have inputEq := NativeSeedAncestry.hit_input entry seed hit
  rw [← inputEq]
  exact ParentSeedCandidates.of_observation _ entry (List.mem_of_getElem? inPrefix) frames (inputEq.symm ▸ parsed)

/-- The quoted seed pins down the original registry packet on the
parent-completed first-read history, outside the seed-collision event. -/
theorem fork_registry_on_scalar_fiber {A : Type} (ambient : Program A) (world other : World)
    (position : ℕ) (key leftFork rightFork : Input)
    (leftView rightView : SharedParentInputView.View)
    (leftParsed : SharedParentInputView.parse leftFork = some leftView)
    (rightParsed : SharedParentInputView.parse rightFork = some rightView)
    (leftNamed : leftFork ∈ ParentSeedCandidates.inputs (OracleProgram.runPrefix position ambient world).run.2)
    (rightNamed : rightFork ∈ ParentSeedCandidates.inputs (OracleProgram.runPrefix position ambient other).run.2)
    (leftQuote : NativeChildSeedView.quote key = some (InputIndexedOracle.block world leftFork 0 64))
    (rightQuote : NativeChildSeedView.quote key = some (InputIndexedOracle.block other rightFork 0 64))
    (fiber : (ParentFactorFiber.extend (OracleProgram.runPrefix position ambient) other).run =
      (ParentFactorFiber.extend (OracleProgram.runPrefix position ambient) world).run)
    (safe : ¬ ProgramParentSeedCollision.Bad ambient world) :
    leftFork = rightFork ∧ leftView = rightView := by
  let past := OracleProgram.runPrefix position ambient
  have parentFiber := ParentFactorFiber.parent_packet past world other fiber
  have samePrefix := congrArg Prod.snd (ParentSeedCompletion.old_packet past world other parentFiber)
  have rightInLeft : rightFork ∈ ParentSeedCandidates.inputs (past world).run.2 := samePrefix ▸ rightNamed
  have rightSeed := ParentSeedCompletion.seed_on_fiber (OracleProgram.prefix_replay position ambient)
    world other rightFork rightInLeft parentFiber
  have sameFork : leftFork = rightFork := by
    by_contra distinct
    exact safe (ProgramParentSeedCollision.prefix_covers ambient world position
      ⟨leftFork, leftNamed, rightFork, rightInLeft, distinct,
        (Option.some.inj (leftQuote.symm.trans rightQuote)).trans rightSeed⟩)
  refine ⟨sameFork, ?_⟩
  rw [sameFork] at leftParsed
  exact Option.some.inj (leftParsed.symm.trans rightParsed)

/-- The actual fork request still contains the accepted registry frame.
Every key in the original registry is a direct source fact of that read. -/
theorem acceptedPrepare_fork_sources (params : Parameters) (helper : BatchParameters) (registry : Registry)
    (data : Data) (helperOpenings : ℕ) (parent : Transcript) (world : World)
    (state : NativeDeferredOpeningBatch.State) (fits : PrepareFramesFit data registry)
    (framed : NativeTranscriptFraming.Framed parent)
    (groupFits : (NativeBabyBearLookupChild.grouped data.requests).length < TranscriptFrame.lengthLimit)
    (flatFits : (NativeBabyBearColumnAuthentication.rowCodec.encode
      ⟨NativeBabyBearLookupChild.multiplicities data.requests, data.flatFits⟩).length < TranscriptFrame.lengthLimit)
    (accepted : (run (prepare params helper registry data helperOpenings parent) world).run.1 = some state) :
    let seed := NativeBabyBearLookupChild.forkSeedInput data state.parent
    ∃ frames, NativeParentInputView.parseParent seed = some frames ∧
      ∀ key ∈ state.sources.val, NativeSeedAncestry.Direct seed (.source key) := by
  dsimp only
  obtain ⟨before, _, _, _, extended, bound, size⟩ :=
    prepare_registry_origin params helper registry data helperOpenings parent world state fits accepted
  obtain ⟨frames, encoded, valid⟩ := NativeTranscriptFraming.of_extension framed extended
  let entry : TranscriptFrame.Frame :=
    ⟨1, NativeCanonicalLookupWire.registryLabel, NativeCanonicalLookupWire.sourcesCodec.encode state.sources⟩
  have registryEncoded : state.parent.input = TranscriptFrame.encodeMany (frames ++ [entry]) := by
    rw [bound]
    exact NativeRootInputView.registry_frames before frames encoded state.sources
  have registryValid : ∀ frame ∈ frames ++ [entry], TranscriptFrame.Valid frame := by
    intro frame member
    rcases List.mem_append.mp member with old | added
    · exact valid frame old
    · cases List.mem_singleton.mp added
      exact ⟨by change NativeCanonicalLookupWire.registryLabel.length < _; decide +kernel, size⟩
  let prepared := NativeBabyBearLookupChild.prepareParent state.parent data.requests data.flatFits
  let label := NativeSharedLookupChild.childLabel
  let context := NativeSharedLookupChild.childContext
  have ext := NativeBabyBearLookupChild.prepareParent_extends state.parent data groupFits flatFits
  obtain ⟨suffix, suffixValid, bytes, _⟩ := ext
  have preparedBytes : prepared.input = TranscriptFrame.encodeMany ((frames ++ [entry]) ++ suffix) := by
    rw [SingleOpeningExposure.encodeMany_append, ← registryEncoded]
    exact bytes
  have preparedValid : ∀ frame ∈ (frames ++ [entry]) ++ suffix, TranscriptFrame.Valid frame := by
    intro frame member
    rcases List.mem_append.mp member with old | added
    · exact registryValid frame old
    · exact suffixValid frame added
  have labelFits : label.length < TranscriptFrame.lengthLimit := by decide +kernel
  have contextFits : context.length < TranscriptFrame.lengthLimit := by decide +kernel
  let seedFrames := NativeForkAncestry.seedFrames ((frames ++ [entry]) ++ suffix) label context
  refine ⟨seedFrames,
    NativeForkAncestry.seedInput_parsed prepared _ label context preparedBytes preparedValid labelFits contextFits, ?_⟩
  intro key present
  have entryPresent : entry ∈ seedFrames :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
  have recognized := NativeRootInputView.recognized_sources seedFrames entry entryPresent state.sources.val
    (NativeRootInputView.registry_complete state.sources)
  have seedEncoded := NativeParentInputView.parent_request_frames prepared _ preparedBytes label context
  have raw : NativeRootInputView.raw (NativeBabyBearLookupChild.forkSeedInput data state.parent) =
      some (NativeRootInputView.mentions seedFrames) := by
    change NativeRootInputView.raw (NativeForkAncestry.seedInput prepared label context) = _
    rw [show (NativeForkAncestry.seedInput prepared label context) = TranscriptFrame.encodeMany seedFrames from seedEncoded]
    exact NativeRootInputView.raw_complete _ (NativeForkAncestry.seedFrames_valid _ label context preparedValid labelFits contextFits)
  change key ∈ NativeParentLedger.direct (NativeBabyBearLookupChild.forkSeedInput data state.parent)
  simpa only [NativeParentLedger.direct, raw, Option.getD_some] using recognized.subset present

/-- An accepted preflight with a nonempty helper-root vector quotes
the calibrated helper context in its actual fork request. -/
theorem acceptedPrepare_fork_helper (params : Parameters) (helper : BatchParameters) (registry : Registry)
    (data : Data) (helperOpenings : ℕ) (parent : Transcript) (world : World)
    (state : NativeDeferredOpeningBatch.State) (fits : PrepareFramesFit data registry)
    (framed : NativeTranscriptFraming.Framed parent)
    (groupFits : (NativeBabyBearLookupChild.grouped data.requests).length < TranscriptFrame.lengthLimit)
    (flatFits : (NativeBabyBearColumnAuthentication.rowCodec.encode
      ⟨NativeBabyBearLookupChild.multiplicities data.requests, data.flatFits⟩).length < TranscriptFrame.lengthLimit)
    (accepted : (run (prepare params helper registry data helperOpenings parent) world).run.1 = some state)
    (nonempty : data.roots.val ≠ []) :
    let seed := NativeBabyBearLookupChild.forkSeedInput data state.parent
    let context := InputIndexedOracle.sha512 world (contextInput helper)
    ∃ frames, NativeParentInputView.parseParent seed = some frames ∧
      NativeSeedAncestry.Direct seed (.helper context) := by
  dsimp only
  obtain ⟨before, wire, encoded, bound, _, registered, size⟩ :=
    prepare_registry_origin params helper registry data helperOpenings parent world state fits accepted
  have requestNonempty : data.requests.val ≠ [] := by
    intro empty
    have lengths := (prepare_checked params helper registry data helperOpenings parent world state accepted).2.1
    have rootLength : data.roots.val.length = (data.requests.val.map Request.repetitions).sum := by
      unfold proofShape at lengths
      simp only [Bool.and_eq_true, decide_eq_true_eq] at lengths
      tauto
    rw [empty] at rootLength
    exact nonempty (List.length_eq_zero_iff.mp rootLength)
  have wireNonempty : wire.val ≠ [] := by
    intro empty
    unfold NativeBabyBearLookupChild.wireRequests at encoded
    obtain ⟨output, read, returned⟩ := Option.bind_eq_some_iff.mp encoded
    split at returned
    · cases Option.some.inj returned
      cases raw : data.requests.val with
      | nil => exact requestNonempty raw
      | cons head tail =>
        rw [raw, List.mapM_cons] at read
        obtain ⟨first, _, read⟩ := Option.bind_eq_some_iff.mp read
        obtain ⟨rest, _, read⟩ := Option.bind_eq_some_iff.mp read
        have out := Option.some.inj read
        change first :: rest = output at out
        change output = [] at empty
        rw [empty] at out
        contradiction
    · contradiction
  let initial := NativeLookupRequestWire.bindRequests parent wire
  let context := InputIndexedOracle.sha512 world (contextInput helper)
  have initialExt : NativeTranscriptExtension.Extends parent initial :=
    NativeTranscriptExtension.absorb parent 1 NativeLookupRequestWire.requestsLabel _
      ⟨by change NativeLookupRequestWire.requestsLabel.length < _; decide +kernel, fits.requests wire encoded⟩
  have firstBinding : ∃ message, NativeParentInputView.frameHelper ⟨1, NativeCanonicalLookupWire.label, message⟩ =
      some context ∧ message.length < TranscriptFrame.lengthLimit ∧
      NativeTranscriptExtension.Extends (NativeTranscript.appendBytes initial NativeCanonicalLookupWire.label message) before := by
    cases list : wire.val with
    | nil => exact False.elim (wireNonempty list)
    | cons request rest =>
      have allowed (item) (member : item ∈ request :: rest) := fits.binding wire encoded item (list.symm ▸ member)
      change (run (bindRequests registry helper wire.val initial) world).run.1 = some before at bound
      rw [list] at bound
      unfold bindRequests at bound
      split at bound
      · contradiction
      next selected selectedAt =>
        simp only [OracleProgram.run_bind, ObservationReplay.run_bind] at bound
        split at bound
        · rename_i keyFits
          let keys : NativePrefixCodec.Vector NativeCanonicalLookupWire.Source := ⟨(run (hashSources selected) world).run.1, keyFits⟩
          let message := bindingBytes request.config context keys
          refine ⟨message, NativeParentInputView.frameHelper_baby_complete ⟨request.config, context, keys⟩,
            allowed request List.mem_cons_self context keys
              ((hashSources_length selected world).trans (bindingSelection_length _ _ _ selectedAt)), ?_⟩
          exact bindRequests_extends registry helper rest _ before world
            (fun item member => allowed item (List.mem_cons_of_mem _ member)) bound
        · contradiction
  obtain ⟨message, recognized, length, after⟩ := firstBinding
  let frame : TranscriptFrame.Frame := ⟨1, NativeCanonicalLookupWire.label, message⟩
  let prepared := NativeBabyBearLookupChild.prepareParent state.parent data.requests data.flatFits
  let label := NativeSharedLookupChild.childLabel
  let domain := NativeSharedLookupChild.childContext
  obtain ⟨frames, bytes, valid⟩ := NativeTranscriptFraming.of_extension framed initialExt
  have frameValid : TranscriptFrame.Valid frame :=
    ⟨by change NativeCanonicalLookupWire.label.length < _; decide +kernel, length⟩
  have registryExt : NativeTranscriptExtension.Extends before state.parent := by
    rw [registered]
    exact NativeTranscriptExtension.absorb before 1 NativeCanonicalLookupWire.registryLabel _
      ⟨by change NativeCanonicalLookupWire.registryLabel.length < _; decide +kernel, size⟩
  obtain ⟨suffix, suffixValid, retained, _⟩ :=
    after.trans (registryExt.trans (NativeBabyBearLookupChild.prepareParent_extends state.parent data groupFits flatFits))
  have preparedBytes : prepared.input = TranscriptFrame.encodeMany ((frames ++ [frame]) ++ suffix) := by
    rw [SingleOpeningExposure.encodeMany_append, SingleOpeningExposure.encodeMany_append, ← bytes]
    simpa only [NativeTranscript.appendBytes, NativeTranscript.absorb, TranscriptFrame.encodeMany,
      List.append_nil, frame] using retained
  have preparedValid : ∀ entry ∈ (frames ++ [frame]) ++ suffix, TranscriptFrame.Valid entry := by
    intro entry member
    rcases List.mem_append.mp member with head | tail
    · rcases List.mem_append.mp head with old | binding
      · exact valid entry old
      · cases List.mem_singleton.mp binding
        exact frameValid
    · exact suffixValid entry tail
  have labelFits : label.length < TranscriptFrame.lengthLimit := by decide +kernel
  have domainFits : domain.length < TranscriptFrame.lengthLimit := by decide +kernel
  let all := NativeForkAncestry.seedFrames ((frames ++ [frame]) ++ suffix) label domain
  refine ⟨all, NativeForkAncestry.seedInput_parsed prepared _ label domain preparedBytes preparedValid labelFits domainFits, ?_⟩
  have seedBytes : NativeBabyBearLookupChild.forkSeedInput data state.parent = TranscriptFrame.encodeMany all :=
    NativeParentInputView.parent_request_frames prepared _ preparedBytes label domain
  have parsed : TranscriptFrame.decodeAll (NativeBabyBearLookupChild.forkSeedInput data state.parent) = some all := by
    rw [seedBytes]
    exact TranscriptFrame.decodeAll_encodeMany _ (NativeForkAncestry.seedFrames_valid _ label domain
      preparedValid labelFits domainFits)
  exact NativeParentLedger.helpers_frame _ all parsed frame
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))) context recognized

section

local instance : DecidableEq Digest := NativeGoldColumnAuthentication.digestDecidableEq

private theorem registeredRoot_at_scalar_first {A : Type} (ambient : Program A) (world : World)
    (params : Parameters) (data : Data) (parent : Transcript)
    (childLog : (run (NativeBabyBearLookupChild.program params data parent) world).run.2.Sublist
      (run ambient world).run.2)
    (key : NativeCanonicalLookupWire.Source) (dummy : Digest) (fact : NativeSeedAncestry.Fact)
    (frames : List TranscriptFrame.Frame)
    (parsed : NativeParentInputView.parseParent (NativeBabyBearLookupChild.forkSeedInput data parent) = some frames)
    (direct : NativeSeedAncestry.Direct (NativeBabyBearLookupChild.forkSeedInput data parent) fact)
    (input : Input) (first : ProgramFirstStreamRead.First ambient world input)
    (quoted : NativeChildSeedView.quote input = some
      (InputIndexedOracle.block world (NativeBabyBearLookupChild.forkSeedInput data parent) 0 64))
    (member : key ∈ NativeSeedAncestry.Keys input fact)
    (seedSafe : ¬SeedQuoteOrder.Bad OracleProgramMachine.step ambient world)
    (rootSafe : CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run ambient world).run.2).2)
    (geometry : NativeBrakedownParameters.Geometry) (heightFits : geometry.height < 64) :
    let before := (OracleProgram.runPrefix first.position ambient world).run.2
    let final := NativeBabyBearLookupTerminal.sourceReferenceLog ambient world dummy
    ∃ checkpoint : MerkleTreeExtractor.QueryLog Input Digest,
      (∀ offset bytes, bytes ≠ [] → ∀ after,
        ⟨(key.1, ⟨geometry.height, heightFits⟩), ⟨key.2, checkpoint⟩⟩ ∈
          (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy
            (before ++ .output input offset bytes :: after)).2.checkpoints.checkpoints) ∧
      NativeBabyBearColumnChecks.snapshotWord geometry dummy key.2 checkpoint =
        NativeBabyBearColumnChecks.snapshotWord geometry dummy key.2 final := by
  let seed := NativeBabyBearLookupChild.forkSeedInput data parent
  have observed := childLog.subset (NativeBabyBearLookupChild.forkSeed_logged params data parent world)
  have positive : InputIndexedOracle.bytes world seed 0 64 ≠ [] := by
    apply List.length_pos_iff.mp
    rw [InputIndexedOracle.bytes_length]
    decide
  obtain ⟨index, ancestry⟩ := NativeSeedAncestry.direct_of_read world (run ambient world).run.2 seed frames
    parsed fact direct 0 _ positive (by decide) observed
  obtain ⟨checkpoint, fixed, retained⟩ := NativeBabyBearLookupChild.checkpoint_of_scalar_ancestry ambient world
    dummy input seed key first seedSafe quoted fact index ancestry member
  refine ⟨checkpoint, fun offset bytes nonempty after => fixed offset bytes nonempty after _, ?_⟩
  exact NativeBabyBearBatchIndexKey.snapshotWord_eq_current ambient world geometry heightFits dummy key.1 key.2
    checkpoint rootSafe (retained ⟨geometry.height, heightFits⟩)

/-- The source checkpoint at the scalar first read follows from the
accepted registry frame and the actual fork observation in the ambient log. -/
theorem registeredSource_at_scalar_first {A : Type} (ambient : Program A) (world : World)
    (params : Parameters) (helper : BatchParameters) (registry : Registry)
    (data : Data) (helperOpenings : ℕ) (parent : Transcript)
    (state : NativeDeferredOpeningBatch.State) (fits : PrepareFramesFit data registry)
    (framed : NativeTranscriptFraming.Framed parent)
    (groupFits : (NativeBabyBearLookupChild.grouped data.requests).length < TranscriptFrame.lengthLimit)
    (flatFits : (NativeBabyBearColumnAuthentication.rowCodec.encode
      ⟨NativeBabyBearLookupChild.multiplicities data.requests, data.flatFits⟩).length < TranscriptFrame.lengthLimit)
    (accepted : (run (prepare params helper registry data helperOpenings parent) world).run.1 = some state)
    (childLog : (run (NativeBabyBearLookupChild.program params data state.parent) world).run.2.Sublist
      (run ambient world).run.2)
    (key : NativeCanonicalLookupWire.Source) (registered : key ∈ state.sources.val) (dummy : Digest)
    (input : Input) (first : ProgramFirstStreamRead.First ambient world input)
    (quoted : NativeChildSeedView.quote input = some
      (InputIndexedOracle.block world (NativeBabyBearLookupChild.forkSeedInput data state.parent) 0 64))
    (seedSafe : ¬SeedQuoteOrder.Bad OracleProgramMachine.step ambient world)
    (rootSafe : CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run ambient world).run.2).2)
    (geometry : NativeBrakedownParameters.Geometry) (heightFits : geometry.height < 64) :
    let before := (OracleProgram.runPrefix first.position ambient world).run.2
    let final := NativeBabyBearLookupTerminal.sourceReferenceLog ambient world dummy
    ∃ checkpoint : MerkleTreeExtractor.QueryLog Input Digest,
      (∀ offset bytes, bytes ≠ [] → ∀ after,
        ⟨(key.1, ⟨geometry.height, heightFits⟩), ⟨key.2, checkpoint⟩⟩ ∈
          (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy
            (before ++ .output input offset bytes :: after)).2.checkpoints.checkpoints) ∧
      NativeBabyBearColumnChecks.snapshotWord geometry dummy key.2 checkpoint =
        NativeBabyBearColumnChecks.snapshotWord geometry dummy key.2 final := by
  obtain ⟨frames, parsed, direct⟩ := acceptedPrepare_fork_sources params helper registry data helperOpenings
    parent world state fits framed groupFits flatFits accepted
  exact registeredRoot_at_scalar_first ambient world params data state.parent childLog key dummy (.source key)
    frames parsed (direct key registered) input first quoted List.mem_cons_self seedSafe rootSafe geometry heightFits

/-- A helper root quoted in the scalar key obtains the same pre-byte
checkpoint guarantee as the registered source roots. -/
theorem registeredHelper_at_scalar_first {A : Type} (ambient : Program A) (world : World)
    (params : Parameters) (helper : BatchParameters) (registry : Registry)
    (data : Data) (helperOpenings : ℕ) (parent : Transcript)
    (state : NativeDeferredOpeningBatch.State) (fits : PrepareFramesFit data registry)
    (framed : NativeTranscriptFraming.Framed parent)
    (groupFits : (NativeBabyBearLookupChild.grouped data.requests).length < TranscriptFrame.lengthLimit)
    (flatFits : (NativeBabyBearColumnAuthentication.rowCodec.encode
      ⟨NativeBabyBearLookupChild.multiplicities data.requests, data.flatFits⟩).length < TranscriptFrame.lengthLimit)
    (accepted : (run (prepare params helper registry data helperOpenings parent) world).run.1 = some state)
    (childLog : (run (NativeBabyBearLookupChild.program params data state.parent) world).run.2.Sublist
      (run ambient world).run.2)
    (root : Digest) (registered : root ∈ data.roots.val) (dummy : Digest)
    (input : Input) (first : ProgramFirstStreamRead.First ambient world input)
    (quoted : NativeChildSeedView.quote input = some
      (InputIndexedOracle.block world (NativeBabyBearLookupChild.forkSeedInput data state.parent) 0 64))
    (rootQuoted : root ∈ NativeParentLedger.roots input)
    (seedSafe : ¬SeedQuoteOrder.Bad OracleProgramMachine.step ambient world)
    (rootSafe : CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run ambient world).run.2).2)
    (geometry : NativeBrakedownParameters.Geometry) (heightFits : geometry.height < 64) :
    let before := (OracleProgram.runPrefix first.position ambient world).run.2
    let final := NativeBabyBearLookupTerminal.sourceReferenceLog ambient world dummy
    ∃ checkpoint : MerkleTreeExtractor.QueryLog Input Digest,
      (∀ offset bytes, bytes ≠ [] → ∀ after,
        ⟨(InputIndexedOracle.sha512 world (contextInput helper), ⟨geometry.height, heightFits⟩), ⟨root, checkpoint⟩⟩ ∈
          (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy
            (before ++ .output input offset bytes :: after)).2.checkpoints.checkpoints) ∧
      NativeBabyBearColumnChecks.snapshotWord geometry dummy root checkpoint =
        NativeBabyBearColumnChecks.snapshotWord geometry dummy root final := by
  have nonempty : data.roots.val ≠ [] := by
    intro empty
    rw [empty] at registered
    exact List.not_mem_nil registered
  obtain ⟨frames, parsed, direct⟩ := acceptedPrepare_fork_helper params helper registry data helperOpenings
    parent world state fits framed groupFits flatFits accepted nonempty
  let context := InputIndexedOracle.sha512 world (contextInput helper)
  exact registeredRoot_at_scalar_first ambient world params data state.parent childLog (context, root) dummy (.helper context)
    frames parsed direct input first quoted (List.mem_map.mpr ⟨root, rootQuoted, rfl⟩) seedSafe rootSafe geometry heightFits

open NativeBabyBearLookupTerminal (sourceReferenceLog)
open NativeBrakedownCalibration (left roleVariables)

/-- A checkpoint fixed at the first read in one execution is retained in
every execution with the same completed first-read history and key. -/
theorem referenceWord_on_scalar_fiber {A : Type} (ambient : Program A) (world other : World)
    (dummy : Digest) (key : NativeCanonicalLookupWire.Source) (input : Input)
    (first : ProgramFirstStreamRead.First ambient world input)
    (otherFirst : ProgramFirstStreamRead.First ambient other input)
    (position : otherFirst.position = first.position)
    (same : (ReceiptCandidateCompletion.extend (OracleProgram.runPrefix first.position ambient) other).run =
      (ReceiptCandidateCompletion.extend (OracleProgram.runPrefix first.position ambient) world).run)
    (geometry : NativeBrakedownParameters.Geometry) (heightFits : geometry.height < 64)
    (checkpoint : MerkleTreeExtractor.QueryLog Input Digest)
    (fixed : ∀ offset bytes, bytes ≠ [] → ∀ after,
      ⟨(key.1, ⟨geometry.height, heightFits⟩), ⟨key.2, checkpoint⟩⟩ ∈
        (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy
          ((OracleProgram.runPrefix first.position ambient world).run.2 ++ .output input offset bytes :: after)).2.checkpoints.checkpoints)
    (safe : CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run ambient other).run.2).2) :
    NativeBabyBearColumnChecks.snapshotWord geometry dummy key.2 checkpoint =
      NativeBabyBearColumnChecks.snapshotWord geometry dummy key.2 (sourceReferenceLog ambient other dummy) := by
  have prefixEq := congrArg Prod.snd
    (ReceiptCandidateCompletion.old_packet (OracleProgram.runPrefix first.position ambient) world other same)
  have before : (OracleProgram.runPrefix otherFirst.position ambient other).run.2 =
      (OracleProgram.runPrefix first.position ambient world).run.2 := by
    rw [position]
    exact prefixEq
  have positive : InputIndexedOracle.bytes other input otherFirst.offset otherFirst.count ≠ [] := by
    apply List.length_pos_iff.mp
    rw [InputIndexedOracle.bytes_length]
    exact otherFirst.positive
  obtain ⟨inside, observed⟩ := List.getElem?_eq_some_iff.mp otherFirst.outputAt
  have split := List.take_append_drop otherFirst.position (run ambient other).run.2
  rw [List.drop_eq_getElem_cons inside, observed, ← otherFirst.history, before] at split
  have retained := fixed otherFirst.offset _ positive ((run ambient other).run.2.drop (otherFirst.position + 1))
  rw [split] at retained
  exact NativeBabyBearBatchIndexKey.snapshotWord_eq_current ambient other geometry heightFits dummy key.1 key.2
    checkpoint safe retained

open NativeBabyBearLookupPolynomial (commitmentTables commitmentTables_eq_of_snapshots) in
/-- With aligned job metadata, the uniform pre-byte checkpoints transport
the entire reference family to the other execution in a first-read fiber. -/
theorem commitmentTables_on_scalar_fiber {A : Type} (ambient : Program A) (world other : World)
    (input : Input) (first : ProgramFirstStreamRead.First ambient world input)
    (otherFirst : ProgramFirstStreamRead.First ambient other input)
    (position : otherFirst.position = first.position)
    (same : (ReceiptCandidateCompletion.extend (OracleProgram.runPrefix first.position ambient) other).run =
      (ReceiptCandidateCompletion.extend (OracleProgram.runPrefix first.position ambient) world).run)
    (n : Usize) (jobs : List NativeBabyBearLookupTerminal.Job) (roots : List Digest)
    (groups : List (List (List ℕ))) (equalities : List (List ℕ))
    (sourceRole helperRole : NativeBrakedownCalibration.Role)
    (isSource : sourceRole = .source ∨ sourceRole = .finalSource)
    (isHelper : helperRole = .helper ∨ helperRole = .finalHelper)
    (sourceSize : 3 + (left .babyBear sourceRole + (roleVariables .babyBear sourceRole - left .babyBear sourceRole)) = n.val)
    (helperSize : left .babyBear helperRole + (roleVariables .babyBear helperRole - left .babyBear helperRole) = n.val)
    (registry otherRegistry : NativeDeferredOpeningBatch.State) (dummy helperContext : Digest)
    (registered : registry.sources = otherRegistry.sources) (rootCount : jobs.length ≤ roots.length)
    (safe : CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run ambient other).run.2).2) :
    let known := fun (geometry : NativeBrakedownParameters.Geometry) (heightFits : geometry.height < 64)
      (key : NativeCanonicalLookupWire.Source) =>
      ∃ checkpoint : MerkleTreeExtractor.QueryLog Input Digest,
        (∀ offset bytes, bytes ≠ [] → ∀ after,
          ⟨(key.1, ⟨geometry.height, heightFits⟩), ⟨key.2, checkpoint⟩⟩ ∈
            (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy
              ((OracleProgram.runPrefix first.position ambient world).run.2 ++ .output input offset bytes :: after)).2.checkpoints.checkpoints) ∧
        NativeBabyBearColumnChecks.snapshotWord geometry dummy key.2 checkpoint =
          NativeBabyBearColumnChecks.snapshotWord geometry dummy key.2 (sourceReferenceLog ambient world dummy)
    let sourceGeometry := ClosedByteMachineBabyBearFieldWork.roleGeometry sourceRole
    let helperGeometry := ClosedByteMachineBabyBearFieldWork.roleGeometry helperRole
    (∀ job ∈ jobs, ∀ slot ∈ job.sourceSlots, ∀ key, registry.sources.val[slot.val]? = some key →
      known sourceGeometry ((ClosedByteMachineBabyBearFieldWork.roleGeometry_supported sourceRole).trans_lt (by decide)) key) →
    (∀ root ∈ roots,
      known helperGeometry ((ClosedByteMachineBabyBearFieldWork.roleGeometry_supported helperRole).trans_lt (by decide))
        (helperContext, root)) →
    commitmentTables n jobs roots groups equalities sourceRole helperRole isSource isHelper sourceSize helperSize
      registry dummy (sourceReferenceLog ambient world dummy) =
    commitmentTables n jobs roots groups equalities sourceRole helperRole isSource isHelper sourceSize helperSize
      otherRegistry dummy (sourceReferenceLog ambient other dummy) := by
  intro known sourceGeometry helperGeometry sources helpers
  apply commitmentTables_eq_of_snapshots n jobs roots groups equalities sourceRole helperRole isSource isHelper
    sourceSize helperSize registry otherRegistry dummy _ _ registered _ rootCount _
  · intro job inJobs slot inJob key found
    obtain ⟨checkpoint, fixed, word⟩ := sources job inJobs slot inJob key found
    exact word.symm.trans (referenceWord_on_scalar_fiber ambient world other dummy key input first otherFirst
      position same sourceGeometry _ checkpoint fixed safe)
  · intro root member
    obtain ⟨checkpoint, fixed, word⟩ := helpers root member
    exact word.symm.trans (referenceWord_on_scalar_fiber ambient world other dummy (helperContext, root) input
      first otherFirst position same helperGeometry _ checkpoint fixed safe)

open NativeBabyBearLookupPrelude (Ready ScalarPrelude) in
open NativeExtensionFields (BabyBear6) in
set_option maxHeartbeats 800000 in
/-- Evidence from the registered preflight, prelude, and scalar prefix
associated with a single first stream read. -/
structure ScalarReference {A : Type} (ambient : Program A) (world : World) (params : Parameters)
    (input : Input) (view : NativeBabyBearScalarKey.View)
    (first : ProgramFirstStreamRead.First ambient world input) where
  helper : BatchParameters
  registry : Registry
  data : Data
  helperOpenings : ℕ
  parent : Transcript
  state : NativeDeferredOpeningBatch.State
  ready : Ready
  prepared : (run (prepare params helper registry data helperOpenings parent) world).run.1 = some state
  framed : NativeTranscriptFraming.Framed parent
  framesFit : PrepareFramesFit data registry
  groupedFit : (NativeBabyBearLookupChild.grouped data.requests).length < TranscriptFrame.lengthLimit
  flatFit : (NativeBabyBearColumnAuthentication.rowCodec.encode
    ⟨NativeBabyBearLookupChild.multiplicities data.requests, data.flatFits⟩).length < TranscriptFrame.lengthLimit
  rootsFit : (NativeRootMessage.encode data.roots.val data.roots.property).length < TranscriptFrame.lengthLimit
  childLog : (run (NativeBabyBearLookupChild.program params data state.parent) world).run.2.Sublist (run ambient world).run.2
  sampled : (run (NativeBabyBearLookupPrelude.prepare params.dimension data.requests data.roots params.lookupFuel
    params.equalityFuel (NativeBabyBearLookupChild.forkedBytes data state.parent world)) world).run.1 = some ready
  prelude : ScalarPrelude world (NativeBabyBearLookupChild.forkedBytes data state.parent world) ready
    (run (NativeBabyBearLookupPrelude.prepare params.dimension data.requests data.roots params.lookupFuel
      params.equalityFuel (NativeBabyBearLookupChild.forkedBytes data state.parent world)) world).run.2
  preludeLog : (run (NativeBabyBearLookupPrelude.prepare params.dimension data.requests data.roots params.lookupFuel
      params.equalityFuel (NativeBabyBearLookupChild.forkedBytes data state.parent world)) world).run.2.Sublist
    (run ambient world).run.2
  next : Transcript
  finished : (NativeLookupBatch.execute NativeExtensionFields.babyBearBasis 31 params.lookupFuel
    (NativeLookupBatch.initial (NativeBabyBearLookupPrelude.schedule data.requests)
      (NativeBabyBearLookupChild.forkedBytes data state.parent world)) world).1.control = .finished next
  groups : prelude.groups =
    (NativeLookupBatch.execute NativeExtensionFields.babyBearBasis 31 params.lookupFuel
      (NativeLookupBatch.initial (NativeBabyBearLookupPrelude.schedule data.requests)
        (NativeBabyBearLookupChild.forkedBytes data state.parent world)) world).1.completed.map
      (fun entry => entry.selection.draws.map (fun draw => draw.coefficients))
  equalities : prelude.equality = (run (NativeLookupEquality.request NativeExtensionFields.babyBearBasis 31
    params.dimension.val params.equalityFuel next data.roots.val data.roots.property) world).run.1.draws.map
      (fun draw => draw.coefficients)
  quote : NativeChildSeedView.quote input = some
    (InputIndexedOracle.block world (NativeBabyBearLookupChild.forkSeedInput data state.parent) 0 64)
  rootQuotes : ∀ root ∈ data.roots.val, root ∈ NativeParentLedger.roots input
  rootCount : ready.jobs.length ≤ data.roots.val.length
  target : NativeTranscriptExtension.Extends ready.transcript ⟨input, ready.transcript.profile⟩
  frames : List TranscriptFrame.Frame
  statement : TranscriptFrame.Frame
  encoded : ready.transcript.input = TranscriptFrame.encodeMany frames
  payloads : List Input
  messages : List Input
  point : List BabyBear6
  trace : NativeBabyBearScalarKey.ReceiptTrace world (frames ++ [statement]) payloads messages point view.before
  numbered : messages.length = view.packet.1.val
  named : ∀ raw ∈ payloads, raw ∈ ReceiptPayloadView.payloads (OracleProgram.runPrefix first.position ambient world).run.2

open NativeBabyBearScalarBatch (Terminal Message verifyRounds roundStep roundMessages roundBytes statementBytes) in
set_option maxHeartbeats 1400000 in
/-- Extract the first-read reference from a successful round of the actual
registered algebra child, including the exact prelude and prefix logs. -/
theorem scalarReference_of_round {A : Type} (ambient : Program A) (world : World)
    (params : Parameters) (helper : BatchParameters) (registry : Registry) (data : Data)
    (helperOpenings : ℕ) (parent : Transcript) (state : NativeDeferredOpeningBatch.State)
    (finished : NativeBabyBearLookupChild.Finished params) (ready : NativeBabyBearLookupPrelude.Ready)
    (prepared : (run (prepare params helper registry data helperOpenings parent) world).run.1 = some state)
    (executed : (run (NativeBabyBearLookupChild.program params data state.parent) world).run.1 = some finished)
    (childLog : (run (NativeBabyBearLookupChild.program params data state.parent) world).run.2.Sublist (run ambient world).run.2)
    (sampled : (run (NativeBabyBearLookupPrelude.prepare params.dimension data.requests data.roots params.lookupFuel
      params.equalityFuel (NativeBabyBearLookupChild.forkedBytes data state.parent world)) world).run.1 = some ready)
    (framesFit : PrepareFramesFit data registry) (framed : NativeTranscriptFraming.Framed parent)
    (groupedFit : (NativeBabyBearLookupChild.grouped data.requests).length < TranscriptFrame.lengthLimit)
    (flatFit : (NativeBabyBearColumnAuthentication.rowCodec.encode
      ⟨NativeBabyBearLookupChild.multiplicities data.requests, data.flatFits⟩).length < TranscriptFrame.lengthLimit)
    (rootsFit : (NativeRootMessage.encode data.roots.val data.roots.property).length < TranscriptFrame.lengthLimit)
    (statementFit : (statementBytes ready.statement).length < TranscriptFrame.lengthLimit)
    (roundFit : ∀ i packet, roundMessages i data.proof = some packet →
      (roundBytes i packet).length < TranscriptFrame.lengthLimit)
    (round : ℕ) (before after : Terminal) (index : Usize) (packet : NativePrefixCodec.Vector Message)
    (numbered : index.val = round) (selected : roundMessages index data.proof = some packet)
    (within : ∀ info, ready.statement.infos.val.head? = some info → round < info.numVariables.val)
    (prefixAccepted : (run (verifyRounds data.proof params.scalarFuel round 0
      ⟨[], ready.statement.claims.val.map NativeFieldWire.babyExtensionValue,
        NativeTranscript.appendBytes ready.transcript NativeScalarBatchWire.statementLabel (statementBytes ready.statement)⟩)
        world).run.1 = some before)
    (roundAccepted : (run (roundStep data.proof params.scalarFuel round before) world).run.1 = some after)
    (safe : ¬ ProgramReceiptCoverage.Bad ambient world) :
    let input := (NativeBabyBearScalarKey.phase before.transcript (index, packet)).pending.input
    ∃ (first : ProgramFirstStreamRead.First ambient world input) (view : NativeBabyBearScalarKey.View)
      (reference : ScalarReference ambient world params input view first),
      NativeBabyBearScalarKey.parse input = some view ∧ view.packet = (index, packet) ∧
      reference.state = state ∧ reference.ready = ready ∧ reference.data = data ∧ reference.point = before.point := by
  obtain ⟨actual, terminal, actualSample, scalar, guard, scalarLog, preludeLog⟩ :=
    NativeBabyBearLookupChild.program_terminal_origin params data state.parent world finished executed
  have readyEq := Option.some.inj (actualSample.symm.trans sampled)
  subst actual
  have roundLog := NativeBabyBearScalarMeaning.verify_round_log ready.statement data.proof params.scalarFuel round
    ready.transcript before terminal world scalar within prefixAccepted
  obtain ⟨first, _⟩ := NativeBabyBearScalarProbability.first_read_of_checked_round ambient world data.proof params.scalarFuel
    round before after index packet numbered selected roundAccepted ((roundLog.trans scalarLog).trans childLog)
  let child := NativeBabyBearLookupChild.forkedBytes data state.parent world
  let forkParent := NativeBabyBearLookupChild.prepareParent state.parent data.requests data.flatFits
  obtain ⟨bytes, bytesEq, childFramed, initialCount⟩ := NativeBabyBearLookupPrelude.fork_receipt_boundary forkParent
    NativeSharedLookupChild.childLabel NativeSharedLookupChild.childContext world (by decide +kernel) (by decide +kernel)
  rw [TypedTranscriptChild.run_forkCore] at bytesEq
  have sameBytes : child = bytes := Option.some.inj bytesEq
  subst bytes
  obtain ⟨next, done, prelude, groups, equalities⟩ := NativeBabyBearLookupPrelude.prepare_scalar_prelude
    params.dimension data.requests data.roots params.lookupFuel params.equalityFuel child world ready sampled
    childFramed initialCount rootsFit
  obtain ⟨parentFrames, encoded, valid⟩ := NativeTranscriptFraming.of_extension
    (NativeBabyBearLookupChild.fork_child_framed forkParent world)
    (NativeBabyBearLookupPrelude.prepare_extends params.dimension data.requests data.roots params.lookupFuel
      params.equalityFuel child world ready rootsFit sampled)
  let stmt : TranscriptFrame.Frame := ⟨1, NativeScalarBatchWire.statementLabel, statementBytes ready.statement⟩
  let initial : Terminal := ⟨[], ready.statement.claims.val.map NativeFieldWire.babyExtensionValue,
    NativeTranscript.appendBytes ready.transcript NativeScalarBatchWire.statementLabel (statementBytes ready.statement)⟩
  have iniBytes : initial.transcript.input = TranscriptFrame.encodeMany (parentFrames ++ [stmt]) := by
    simp only [initial, stmt, NativeTranscript.appendBytes, NativeTranscript.absorb, encoded,
      SingleOpeningExposure.encodeMany_append, TranscriptFrame.encodeMany, List.append_nil]
  have iniValid : ∀ frame ∈ parentFrames ++ [stmt], TranscriptFrame.Valid frame := by
    intro frame member
    rcases List.mem_append.mp member with old | added
    · exact valid frame old
    · cases List.mem_singleton.mp added
      exact ⟨by change NativeScalarBatchWire.statementLabel.length < _; decide +kernel, statementFit⟩
  have loop : ∃ info, ready.statement.infos.val.head? = some info ∧
      NativeBabyBearScalarBatch.preflight ready.statement data.proof = true ∧
      (run (verifyRounds data.proof params.scalarFuel info.numVariables.val 0 initial) world).run.2.Sublist
        (run ambient world).run.2 := by
    unfold NativeBabyBearScalarBatch.verify at scalar scalarLog
    by_cases prechecked : NativeBabyBearScalarBatch.preflight ready.statement data.proof = true
    · rw [ite_eq_left prechecked] at scalar scalarLog
      cases head : ready.statement.infos.val.head? with
      | none => rw [head] at scalar; contradiction
      | some info =>
        rw [head] at scalarLog
        exact ⟨info, rfl, prechecked, scalarLog.trans childLog⟩
    · rw [ite_eq_right prechecked] at scalar
      contradiction
  obtain ⟨info, head, prechecked, embedded⟩ := loop
  obtain ⟨view, payloads, messages, parsed, packetEq, length, trace, named⟩ :=
    NativeBabyBearScalarKey.round_prefix_named_at_first ambient ready.statement data.proof params.scalarFuel
      round info.numVariables.val world initial before (parentFrames ++ [stmt]) (index, packet)
      prechecked rfl iniBytes iniValid roundFit (roundFit index packet selected) numbered
      (Nat.le_of_lt (within info head)) prefixAccepted embedded first safe
  obtain ⟨quoted, rootQuotes⟩ := NativeBabyBearLookupChild.scalar_round_ancestry params data state.parent world
    ready round before index packet rootsFit statementFit roundFit sampled prefixAccepted selected
  have target := NativeBabyBearLookupChild.scalar_round_descends params data world ready round before index packet
    statementFit roundFit prefixAccepted selected
  obtain ⟨suffix, validSuffix, encodedTarget, _⟩ := target
  have guardCount := (NativeBabyBearLookupTerminal.guardOpeningInputs_checked _ _ _ _ _ ready.jobs
    data.helperValues.val data.sourceValues.val terminal finished.inputs guard).1
  have count := (NativeBabyBearLookupTerminal.checkJobs_count _ _ _ _ _ _ _ guardCount).1
  rw [List.length_map] at count
  have shape := (prepare_checked params helper registry data helperOpenings parent world state prepared).2.1
  unfold proofShape at shape
  simp only [Bool.and_eq_true, decide_eq_true_eq] at shape
  have rootCount : ready.jobs.length ≤ data.roots.val.length := by
    have eq : data.helperValues.val.length = data.roots.val.length := by
      have a : data.helperValues.val.length = (data.requests.val.map Request.repetitions).sum := by tauto
      have b : data.roots.val.length = (data.requests.val.map Request.repetitions).sum := by tauto
      exact a.trans b.symm
    rw [count, eq]
  refine ⟨first, view, ⟨helper, registry, data, helperOpenings, parent, state, ready, prepared, framed, framesFit,
    groupedFit, flatFit, rootsFit, childLog, sampled, prelude, preludeLog.trans childLog, next, done, groups, equalities,
    quoted, rootQuotes, rootCount, ⟨suffix, validSuffix, encodedTarget, rfl⟩,
    parentFrames, stmt, encoded, payloads, messages, before.point, trace, length, named⟩,
    parsed, packetEq, rfl, rfl, rfl, rfl⟩

open NativeBabyBearLookupPolynomial (commitmentTables Tables) in
def ScalarReference.tables {A : Type} {ambient : Program A} {world : World}
    {params : Parameters} {input : Input} {view : NativeBabyBearScalarKey.View}
    {first : ProgramFirstStreamRead.First ambient world input}
    (reference : ScalarReference ambient world params input view first)
    (sourceRole helperRole : NativeBrakedownCalibration.Role)
    (isSource : sourceRole = .source ∨ sourceRole = .finalSource)
    (isHelper : helperRole = .helper ∨ helperRole = .finalHelper)
    (sourceSize : 3 + (left .babyBear sourceRole + (roleVariables .babyBear sourceRole - left .babyBear sourceRole)) =
      params.dimension.val)
    (helperSize : left .babyBear helperRole + (roleVariables .babyBear helperRole - left .babyBear helperRole) =
      params.dimension.val)
    (dummy : Digest) : List (Tables params.dimension.val) :=
  commitmentTables params.dimension reference.ready.jobs reference.data.roots.val
    (reference.prelude.groups.map (List.map NativeFieldVector.State.values))
    (reference.prelude.equality.map NativeFieldVector.State.values) sourceRole helperRole isSource isHelper
    sourceSize helperSize reference.state dummy (sourceReferenceLog ambient world dummy)

open NativeBabyBearLookupPolynomial (polynomials) in
open NativeExtensionFields (BabyBear6) in
def ScalarReference.healingRoots {A : Type} {ambient : Program A} {world : World}
    {params : Parameters} {input : Input} {view : NativeBabyBearScalarKey.View}
    {first : ProgramFirstStreamRead.First ambient world input}
    (reference : ScalarReference ambient world params input view first)
    (sourceRole helperRole : NativeBrakedownCalibration.Role)
    (isSource : sourceRole = .source ∨ sourceRole = .finalSource)
    (isHelper : helperRole = .helper ∨ helperRole = .finalHelper)
    (sourceSize : 3 + (left .babyBear sourceRole + (roleVariables .babyBear sourceRole - left .babyBear sourceRole)) =
      params.dimension.val)
    (helperSize : left .babyBear helperRole + (roleVariables .babyBear helperRole - left .babyBear helperRole) =
      params.dimension.val)
    (dummy : Digest) : Finset BabyBear6 :=
  view.roots (polynomials (reference.tables sourceRole helperRole isSource isHelper sourceSize helperSize dummy) reference.point)

open NativeBabyBearLookupPolynomial (commitmentTables degrees truth polynomials verified_root_hit degrees_cap) in
open NativeExtensionFields (babyBearBasis) in
open NativeBabyBearScalarBatch (Terminal roundMessages roundBytes checkRound statementBytes) in
open NativeScalarBatchWire (roundLabel challengeLabel) in
set_option maxHeartbeats 1800000 in
/-- A false initial claim and the honest terminal vector for the actual
commitment batch produce an attained, bounded root test at the first read. -/
theorem scalar_healing_reference {A : Type} (ambient : Program A) (world : World)
    (params : Parameters) (helper : BatchParameters) (registry : Registry) (data : Data)
    (helperOpenings : ℕ) (parent : Transcript) (state : NativeDeferredOpeningBatch.State)
    (finished : NativeBabyBearLookupChild.Finished params) (ready : NativeBabyBearLookupPrelude.Ready)
    (terminal : Terminal) (next : Transcript)
    (prepared : (run (prepare params helper registry data helperOpenings parent) world).run.1 = some state)
    (executed : (run (NativeBabyBearLookupChild.program params data state.parent) world).run.1 = some finished)
    (childLog : (run (NativeBabyBearLookupChild.program params data state.parent) world).run.2.Sublist (run ambient world).run.2)
    (sampled : (run (NativeBabyBearLookupPrelude.prepare params.dimension data.requests data.roots params.lookupFuel
      params.equalityFuel (NativeBabyBearLookupChild.forkedBytes data state.parent world)) world).run.1 = some ready)
    (scalar : (run (NativeBabyBearScalarBatch.verify ready.statement data.proof params.scalarFuel ready.transcript)
      world).run.1 = some terminal)
    (framesFit : PrepareFramesFit data registry) (framed : NativeTranscriptFraming.Framed parent)
    (groupedFit : (NativeBabyBearLookupChild.grouped data.requests).length < TranscriptFrame.lengthLimit)
    (flatFit : (NativeBabyBearColumnAuthentication.rowCodec.encode
      ⟨NativeBabyBearLookupChild.multiplicities data.requests, data.flatFits⟩).length < TranscriptFrame.lengthLimit)
    (rootsFit : (NativeRootMessage.encode data.roots.val data.roots.property).length < TranscriptFrame.lengthLimit)
    (statementFit : (statementBytes ready.statement).length < TranscriptFrame.lengthLimit)
    (roundFit : ∀ i packet, roundMessages i data.proof = some packet →
      (roundBytes i packet).length < TranscriptFrame.lengthLimit)
    (safe : ¬ ProgramReceiptCoverage.Bad ambient world)
    (sourceRole helperRole : NativeBrakedownCalibration.Role)
    (isSource : sourceRole = .source ∨ sourceRole = .finalSource)
    (isHelper : helperRole = .helper ∨ helperRole = .finalHelper)
    (sourceSize : 3 + (left .babyBear sourceRole + (roleVariables .babyBear sourceRole - left .babyBear sourceRole)) =
      params.dimension.val)
    (helperSize : left .babyBear helperRole + (roleVariables .babyBear helperRole - left .babyBear helperRole) =
      params.dimension.val)
    (dummy : Digest) :
    let machine := (NativeLookupBatch.execute babyBearBasis 31 params.lookupFuel
      (NativeLookupBatch.initial (NativeBabyBearLookupPrelude.schedule data.requests)
        (NativeBabyBearLookupChild.forkedBytes data state.parent world)) world).1
    let tables := commitmentTables params.dimension ready.jobs data.roots.val
      (machine.completed.map fun entry => entry.selection.draws.map fun draw => draw.coefficients.values)
      ((run (NativeLookupEquality.request babyBearBasis 31 params.dimension.val params.equalityFuel next
        data.roots.val data.roots.property) world).run.1.draws.map fun draw => draw.coefficients.values)
      sourceRole helperRole isSource isHelper sourceSize helperSize state dummy (sourceReferenceLog ambient world dummy)
    machine.control = .finished next →
    (∀ info, ready.statement.infos.val.head? = some info → info.numVariables.val = params.dimension.val) →
    (ready.statement.infos.val.map fun info => info.maxMultiplicands.val) = degrees tables →
    ready.statement.claims.val.map NativeFieldWire.babyExtensionValue ≠ truth tables [] →
    terminal.expected = truth tables terminal.point →
    ∃ (before : Terminal) (packet : NativeBabyBearScalarKey.Packet),
      let input := (NativeBabyBearScalarKey.phase before.transcript packet).pending.input
      ∃ (first : ProgramFirstStreamRead.First ambient world input) (view : NativeBabyBearScalarKey.View)
        (reference : ScalarReference ambient world params input view first),
        NativeBabyBearScalarKey.parse input = some view ∧
        (reference.healingRoots sourceRole helperRole isSource isHelper sourceSize helperSize dummy).card ≤ 4 ∧
        world ∈ NativeBabyBearScalarProbability.eventualHit
          (NativeTranscript.appendBytes before.transcript roundLabel (roundBytes packet.1 packet.2))
          challengeLabel (reference.healingRoots sourceRole helperRole isSource isHelper sourceSize helperSize dummy) := by
  intro machine tables done dimension matching wrong correct
  obtain ⟨round, before, after, index, packet, field, range, numbered, selected, prefixAccepted, roundAccepted, sampledField, hit⟩ :=
    verified_root_hit tables ready.statement data.proof params.scalarFuel ready.transcript terminal world
      scalar dimension matching wrong correct
  obtain ⟨first, view, reference, parsed, packetEq, stateEq, readyEq, dataEq, pointEq⟩ :=
    scalarReference_of_round ambient world params helper registry data helperOpenings parent state finished ready
      prepared executed childLog sampled framesFit framed groupedFit flatFit rootsFit statementFit roundFit
      round before after index packet numbered selected (fun info head => by rw [dimension info head]; exact range)
      prefixAccepted roundAccepted safe
  have finishedRef := reference.finished
  rw [stateEq, dataEq] at finishedRef
  have nextEq := NativeLookupBatch.Control.finished.inj (finishedRef.symm.trans done)
  have groupEq := reference.groups
  have equalityEq := reference.equalities
  have sameTables : reference.tables sourceRole helperRole isSource isHelper sourceSize helperSize dummy = tables := by
    unfold ScalarReference.tables
    rw [groupEq, equalityEq]
    simp only [List.map_map, Function.comp_def]
    rw [stateEq, readyEq, dataEq, nextEq]
  have prechecked : NativeBabyBearScalarBatch.preflight ready.statement data.proof = true := by
    unfold NativeBabyBearScalarBatch.verify at scalar
    split at scalar
    · assumption
    · contradiction
  have widths := NativeBabyBearScalarMeaning.roundMessages_widths ready.statement data.proof index packet prechecked selected
  rw [matching] at widths
  obtain ⟨actual, received, _, atRound, actualPacket, checked, _, _, _⟩ :=
    NativeBabyBearScalarMeaning.roundStep_origin data.proof params.scalarFuel round before after world roundAccepted
  have sameIndex : actual = index := Fin.ext (atRound.trans numbered.symm)
  subst actual
  have samePacket := Option.some.inj (actualPacket.symm.trans selected)
  subst received
  have rootsEq := view.roots_eq (degrees tables) before.expected (polynomials tables before.point)
    (by rw [packetEq]; exact widths) (by rw [packetEq]; exact checked)
  refine ⟨before, (index, packet), first, view, reference, parsed, ?_, ?_⟩
  · unfold ScalarReference.healingRoots
    rw [sameTables, pointEq, rootsEq, packetEq]
    exact (NativeBabyBearScalarMeaning.healingRoots_card _ _ _ _).trans (degrees_cap tables)
  · refine ⟨params.scalarFuel, field, after.transcript, sampledField, ?_⟩
    unfold ScalarReference.healingRoots
    rw [sameTables, pointEq, rootsEq, packetEq]
    exact hit

open NativeBabyBearLookupPolynomial (commitmentTables polynomials) in
set_option maxHeartbeats 1600000 in
/-- On the completed first-read history, the two native reference
executions use the same healing roots, up to the receipt-collision event. -/
theorem ScalarReference.roots_on_fiber {A : Type} (ambient : Program A) (world other : World)
    (params : Parameters) (input : Input) (view : NativeBabyBearScalarKey.View)
    (first : ProgramFirstStreamRead.First ambient world input)
    (otherFirst : ProgramFirstStreamRead.First ambient other input)
    (l : ScalarReference ambient world params input view first)
    (r : ScalarReference ambient other params input view otherFirst)
    (position : otherFirst.position = first.position)
    (fiber : (ParentFactorFiber.extend (OracleProgram.runPrefix first.position ambient) other).run =
      (ParentFactorFiber.extend (OracleProgram.runPrefix first.position ambient) world).run)
    (sourceRole helperRole : NativeBrakedownCalibration.Role)
    (isSource : sourceRole = .source ∨ sourceRole = .finalSource)
    (isHelper : helperRole = .helper ∨ helperRole = .finalHelper)
    (sourceSize : 3 + (left .babyBear sourceRole + (roleVariables .babyBear sourceRole - left .babyBear sourceRole)) =
      params.dimension.val)
    (helperSize : left .babyBear helperRole + (roleVariables .babyBear helperRole - left .babyBear helperRole) =
      params.dimension.val)
    (dummy : Digest)
    (leftCoverage : ¬ ProgramReceiptCoverage.Bad ambient world)
    (rightCoverage : ¬ ProgramReceiptCoverage.Bad ambient other)
    (leftOrder : ¬ SeedQuoteOrder.Bad OracleProgramMachine.step ambient world)
    (rightOrder : ¬ SeedQuoteOrder.Bad OracleProgramMachine.step ambient other)
    (seedSafe : ¬ ProgramParentSeedCollision.Bad ambient world)
    (leftSafe : CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run ambient world).run.2).2)
    (rightSafe : CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run ambient other).run.2).2) :
    let tables := fun {w : World} {read : ProgramFirstStreamRead.First ambient w input}
        (candidate : ScalarReference ambient w params input view read) =>
      commitmentTables params.dimension candidate.ready.jobs candidate.data.roots.val
        (candidate.prelude.groups.map (List.map NativeFieldVector.State.values))
        (candidate.prelude.equality.map NativeFieldVector.State.values) sourceRole helperRole isSource isHelper
        sourceSize helperSize candidate.state dummy (sourceReferenceLog ambient w dummy)
    view.roots (polynomials (tables l) l.point) = view.roots (polynomials (tables r) r.point) ∨
      ReceiptDigestFixation.Collision (OracleProgram.runPrefix first.position ambient world).run.2 world := by
  intro tables
  let past := OracleProgram.runPrefix first.position ambient
  have receipts := ParentFactorFiber.receipt_packet (OracleProgram.prefix_replay first.position ambient) world other fiber
  obtain ⟨lView, lWire, lParsed, lSources, lGrouped, lRead, lEncoded⟩ :=
    acceptedPrepare_fork_requests params l.helper l.registry l.data l.helperOpenings l.parent world l.state
      l.framesFit l.framed l.groupedFit l.flatFit l.prepared
  obtain ⟨rView, rWire, rParsed, rSources, rGrouped, rRead, rEncoded⟩ :=
    acceptedPrepare_fork_requests params r.helper r.registry r.data r.helperOpenings r.parent other r.state
      r.framesFit r.framed r.groupedFit r.flatFit r.prepared
  obtain ⟨lf, lp, _⟩ := acceptedPrepare_fork_sources params l.helper l.registry l.data l.helperOpenings l.parent world
    l.state l.framesFit l.framed l.groupedFit l.flatFit l.prepared
  obtain ⟨rf, rp, _⟩ := acceptedPrepare_fork_sources params r.helper r.registry r.data r.helperOpenings r.parent other
    r.state r.framesFit r.framed r.groupedFit r.flatFit r.prepared
  have lNamed := fork_named_at_scalar_first ambient world input _ first lf lp
    (l.childLog.subset (NativeBabyBearLookupChild.forkSeed_logged params l.data l.state.parent world)) l.quote leftOrder
  have rNamed := fork_named_at_scalar_first ambient other input _ otherFirst rf rp
    (r.childLog.subset (NativeBabyBearLookupChild.forkSeed_logged params r.data r.state.parent other)) r.quote rightOrder
  rw [position] at rNamed
  obtain ⟨_, sameView⟩ := fork_registry_on_scalar_fiber ambient world other first.position input _ _
    lView rView lParsed rParsed lNamed rNamed l.quote r.quote fiber seedSafe
  have sources := lSources.symm.trans ((congrArg SharedParentInputView.View.sources sameView).trans rSources)
  have requests := fork_requests_eq l.data r.data lView rView sameView lWire rWire lRead rRead lGrouped rGrouped lEncoded rEncoded
  have lFramed := NativeBabyBearLookupChild.fork_child_framed
    (NativeBabyBearLookupChild.prepareParent l.state.parent l.data.requests l.data.flatFits) world
  have rFramed := NativeBabyBearLookupChild.fork_child_framed
    (NativeBabyBearLookupChild.prepareParent r.state.parent r.data.requests r.data.flatFits) other
  obtain ⟨_, lBoundary⟩ := NativeBabyBearLookupPrelude.prepare_helper_root_boundary params.dimension l.data.requests
    l.data.roots params.lookupFuel params.equalityFuel _ world l.ready lFramed l.rootsFit l.sampled
  obtain ⟨_, rBoundary⟩ := NativeBabyBearLookupPrelude.prepare_helper_root_boundary params.dimension r.data.requests
    r.data.roots params.lookupFuel params.equalityFuel _ other r.ready rFramed r.rootsFit r.sampled
  have roots := (NativeBabyBearLookupPrelude.helper_roots_on_scalar_key l.trace r.trace l.numbered r.numbered
    l.encoded r.encoded lBoundary rBoundary).1
  rcases NativeBabyBearLookupPrelude.ScalarPrelude.coefficients_at_first ambient l.prelude r.prelude
    l.trace r.trace l.numbered r.numbered l.encoded r.encoded lFramed rFramed l.target r.target first otherFirst
    position l.preludeLog r.preludeLog leftCoverage rightCoverage receipts with ⟨groups, equalities⟩ | collision
  · have rightSample := r.sampled
    rw [← requests] at rightSample
    have groupWords := groups.symm
    rw [l.groups, r.groups] at groupWords
    simp only [List.map_map, Function.comp_def] at groupWords
    have equalityWords := equalities.symm
    rw [l.equalities, r.equalities] at equalityWords
    simp only [List.map_map, Function.comp_def] at equalityWords
    have rightDone := r.finished
    rw [← requests] at rightDone groupWords
    have jobs := (NativeBabyBearLookupPrelude.prepare_eq_of_coefficients params.dimension l.data.requests
      l.data.roots r.data.roots params.lookupFuel params.equalityFuel
      (NativeBabyBearLookupChild.forkedBytes l.data l.state.parent world)
      (NativeBabyBearLookupChild.forkedBytes r.data r.state.parent other)
      l.next r.next world other l.ready r.ready l.sampled rightSample l.finished rightDone groupWords equalityWords).2
    have tableEq : tables l = tables r := by
      dsimp only [tables]
      rw [← jobs, ← (congrArg Subtype.val roots), groups, equalities]
      apply commitmentTables_on_scalar_fiber ambient world other input first otherFirst position receipts
        params.dimension l.ready.jobs l.data.roots.val _ _ sourceRole helperRole isSource isHelper sourceSize helperSize
        l.state r.state dummy (InputIndexedOracle.sha512 world (contextInput l.helper)) sources l.rootCount rightSafe
      · intro _ _ slot _ key found
        exact registeredSource_at_scalar_first ambient world params l.helper l.registry l.data l.helperOpenings l.parent
          l.state l.framesFit l.framed l.groupedFit l.flatFit l.prepared l.childLog key
          (List.mem_of_getElem? found) dummy input first l.quote leftOrder leftSafe _ _
      · intro root member
        exact registeredHelper_at_scalar_first ambient world params l.helper l.registry l.data l.helperOpenings l.parent
          l.state l.framesFit l.framed l.groupedFit l.flatFit l.prepared l.childLog root member dummy input first
          l.quote (l.rootQuotes root member) leftOrder leftSafe _ _
    have namedRight := r.named
    rw [position] at namedRight
    rcases l.trace.point_on_key_fiber (OracleProgram.prefix_replay first.position ambient)
      r.trace l.numbered r.numbered l.named namedRight receipts with pointEq | collision
    · exact Or.inl (by rw [tableEq, pointEq])
    · exact Or.inr collision
  · exact Or.inr collision

/-- A comparison fixes the two Brakedown roles and their common scalar dimension. -/
structure ScalarHealingGeometry (params : Parameters) where
  source : NativeBrakedownCalibration.Role
  helper : NativeBrakedownCalibration.Role
  isSource : source = .source ∨ source = .finalSource
  isHelper : helper = .helper ∨ helper = .finalHelper
  sourceSize : 3 + (left .babyBear source + (roleVariables .babyBear source - left .babyBear source)) =
    params.dimension.val
  helperSize : left .babyBear helper + (roleVariables .babyBear helper - left .babyBear helper) =
    params.dimension.val

/-- An attained healing test at a particular first read of the ambient
execution. The root set is calculated from the native reference, rather
than supplied independently of the correcting round. -/
structure ScalarHealingAt {A : Type} (ambient : Program A) (world : World)
    (params : Parameters) (geometry : ScalarHealingGeometry params) (dummy : Digest)
    (position : ℕ) (input : Input) where
  parent : Transcript
  packet : NativeBabyBearScalarKey.Packet
  key : (NativeBabyBearScalarKey.phase parent packet).pending.input = input
  first : ProgramFirstStreamRead.First ambient world input
  numbered : first.position = position
  view : NativeBabyBearScalarKey.View
  parsed : NativeBabyBearScalarKey.parse input = some view
  reference : ScalarReference ambient world params input view first
  count : (reference.healingRoots geometry.source geometry.helper geometry.isSource geometry.isHelper
    geometry.sourceSize geometry.helperSize dummy).card ≤ 4
  hit : world ∈ NativeBabyBearScalarProbability.eventualHit
    (NativeTranscript.appendBytes parent NativeScalarBatchWire.roundLabel
      (NativeBabyBearScalarBatch.roundBytes packet.1 packet.2))
    NativeScalarBatchWire.challengeLabel
    (reference.healingRoots geometry.source geometry.helper geometry.isSource geometry.isHelper
      geometry.sourceSize geometry.helperSize dummy)

def ScalarHealingAt.test {A : Type} {ambient : Program A} {world : World}
    {params : Parameters} {geometry : ScalarHealingGeometry params} {dummy : Digest}
    {position : ℕ} {input : Input}
    (witness : ScalarHealingAt ambient world params geometry dummy position input) : Set World :=
  NativeBabyBearScalarProbability.eventualHit
    (NativeTranscript.appendBytes witness.parent NativeScalarBatchWire.roundLabel
      (NativeBabyBearScalarBatch.roundBytes witness.packet.1 witness.packet.2))
    NativeScalarBatchWire.challengeLabel
    (witness.reference.healingRoots geometry.source geometry.helper geometry.isSource geometry.isHelper
      geometry.sourceSize geometry.helperSize dummy)

/-- The existing shared failure ledger covers the exclusions needed to
compare two attained scalar tests on the same completed history. -/
structure ScalarHealingGood {A : Type} (ambient : Program A) (world : World) (dummy : Digest) : Prop where
  coverage : ¬ ProgramReceiptCoverage.Bad ambient world
  receipt : ¬ ProgramReceiptCollision.Bad ambient world
  seedOrder : ¬ SeedQuoteOrder.Bad OracleProgramMachine.step ambient world
  seedCollision : ¬ ProgramParentSeedCollision.Bad ambient world
  roots : CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
    (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run ambient world).run.2).2

set_option maxHeartbeats 1000000 in
theorem ScalarHealingAt.test_eq {A : Type} {ambient : Program A} {world other : World}
    {params : Parameters} {geometry : ScalarHealingGeometry params} {dummy : Digest}
    {position : ℕ} {input : Input}
    (reference : ScalarHealingAt ambient world params geometry dummy position input)
    (witness : ScalarHealingAt ambient other params geometry dummy position input)
    (referenceGood : ScalarHealingGood ambient world dummy) (otherGood : ScalarHealingGood ambient other dummy)
    (fiber : (ParentFactorFiber.extend (OracleProgram.runPrefix position ambient) other).run =
      (ParentFactorFiber.extend (OracleProgram.runPrefix position ambient) world).run) :
    reference.test = witness.test := by
  rcases reference with ⟨parent, packet, key, first, number, view, parsed, ref, count, hit⟩
  rcases witness with ⟨otherParent, otherPacket, otherKey, otherFirst, otherNumber, otherView, otherParsed, otherRef,
    otherCount, otherHit⟩
  have viewEq := Option.some.inj (parsed.symm.trans otherParsed)
  subst otherView
  have samePosition := otherNumber.trans number.symm
  rw [← number] at fiber
  rcases ref.roots_on_fiber ambient world other params input view first otherFirst otherRef samePosition fiber
    geometry.source geometry.helper geometry.isSource geometry.isHelper geometry.sourceSize geometry.helperSize dummy
    referenceGood.coverage otherGood.coverage referenceGood.seedOrder otherGood.seedOrder referenceGood.seedCollision
    referenceGood.roots otherGood.roots with same | collision
  · have sameRoots : ref.healingRoots geometry.source geometry.helper geometry.isSource geometry.isHelper
        geometry.sourceSize geometry.helperSize dummy =
      otherRef.healingRoots geometry.source geometry.helper geometry.isSource geometry.isHelper
        geometry.sourceSize geometry.helperSize dummy := same
    simp only [test, sameRoots]
    exact NativeBabyBearScalarProbability.eventualHit_eq_of_key _ _ _ (key.trans otherKey.symm) _
  · exact False.elim (referenceGood.receipt (ProgramReceiptCollision.prefix_covers ambient world first.position collision))

open MeasureTheory ProbabilityTheory in
open OracleSpec OracleComp in
open InputIndexedOracle (law) in
theorem ScalarHealingAt.conditional_test_le {A : Type} {ambient : Program A} {world : World}
    {params : Parameters} {geometry : ScalarHealingGeometry params} {dummy : Digest}
    {position : ℕ} {input : Input}
    (witness : ScalarHealingAt ambient world params geometry dummy position input) :
    let past := ParentFactorFiber.extend (OracleProgram.runPrefix position ambient)
    (law[|{other | (past other).run = (past world).run}]) witness.test ≤
      (4 : ENNReal) / (NativeFields.babyBearModulus ^ 6 : ℕ) := by
  rcases witness with ⟨parent, packet, key, first, number, view, parsed, reference, count, hit⟩
  subst input
  subst position
  have bound := NativeBabyBearScalarProbability.eventual_hit_le_completed_first ambient world parent packet
    view parsed first dummy
    (reference.healingRoots geometry.source geometry.helper geometry.isSource geometry.isHelper
      geometry.sourceSize geometry.helperSize dummy)
  exact bound.trans (by gcongr; exact_mod_cast count)

open MeasureTheory ProbabilityTheory in
open OracleSpec OracleComp in
open InputIndexedOracle (law) in
/-- Choose a good witness on the completed history only when one is
attained. All good hits on that history then lie in its one fixed test. -/
theorem scalar_healing_good_conditional_le {A : Type} (ambient : Program A) (world : World)
    (params : Parameters) (geometry : ScalarHealingGeometry params) (dummy : Digest)
    (position : ℕ) (input : Input) :
    let past := ParentFactorFiber.extend (OracleProgram.runPrefix position ambient)
    let posterior := law[|{other | (past other).run = (past world).run}]
    posterior {other | ScalarHealingGood ambient other dummy ∧
      Nonempty (ScalarHealingAt ambient other params geometry dummy position input)} ≤
      (4 : ENNReal) / (NativeFields.babyBearModulus ^ 6 : ℕ) := by
  intro past posterior
  let event := fun other => ScalarHealingGood ambient other dummy ∧
    Nonempty (ScalarHealingAt ambient other params geometry dummy position input)
  let replay := ParentFactorFiber.replay (OracleProgram.prefix_replay position ambient)
  by_cases attained : ∃ reference, (past reference).run = (past world).run ∧
      event reference
  · obtain ⟨reference, packet, good, ⟨witness⟩⟩ := attained
    have cover := FactorPosteriorMismatch.conditional_mono replay world event
      (fun other => other ∈ witness.test) (by
        rintro other same ⟨safe, ⟨otherWitness⟩⟩
        have equal := witness.test_eq otherWitness good safe (same.trans packet.symm)
        exact equal.symm ▸ otherWitness.hit)
    have bound := witness.conditional_test_le
    have fiberEq : {other | (past other).run = (past reference).run} =
        {other | (past other).run = (past world).run} := by
      ext other
      exact ⟨fun h => h.trans packet, fun h => h.trans packet.symm⟩
    change (law[|{other | (past other).run = (past reference).run}]) witness.test ≤ _ at bound
    rw [fiberEq] at bound
    exact cover.trans bound
  · have cover := FactorPosteriorMismatch.conditional_mono replay world event (fun _ => False)
      (fun other same hit => attained ⟨other, same, hit⟩)
    exact cover.trans (by simp)

open MeasureTheory ProbabilityTheory in
open OracleSpec OracleComp in
open InputIndexedOracle (law) in
/-- The completed cut has at most one active scalar stream key. Thus a
single conditional bound covers all attained witnesses at this position. -/
theorem scalar_healing_position_conditional_le {A : Type} (ambient : Program A) (world : World)
    (params : Parameters) (geometry : ScalarHealingGeometry params) (dummy : Digest)
    (position : ℕ) :
    let past := ParentFactorFiber.extend (OracleProgram.runPrefix position ambient)
    let posterior := law[|{other | (past other).run = (past world).run}]
    posterior {other | ScalarHealingGood ambient other dummy ∧
      ∃ input, Nonempty (ScalarHealingAt ambient other params geometry dummy position input)} ≤
      (4 : ENNReal) / (NativeFields.babyBearModulus ^ 6 : ℕ) := by
  intro past posterior
  let event := fun other => ScalarHealingGood ambient other dummy ∧
    ∃ input, Nonempty (ScalarHealingAt ambient other params geometry dummy position input)
  let replay := ParentFactorFiber.replay (OracleProgram.prefix_replay position ambient)
  by_cases attained : ∃ reference, (past reference).run = (past world).run ∧ event reference
  · obtain ⟨reference, same, _, input, ⟨witness⟩⟩ := attained
    have active := witness.first.active
    rw [witness.numbered] at active
    have cover := FactorPosteriorMismatch.conditional_mono replay world event
      (fun other => ScalarHealingGood ambient other dummy ∧
        Nonempty (ScalarHealingAt ambient other params geometry dummy position input)) (by
        rintro other fiber ⟨good, otherInput, ⟨otherWitness⟩⟩
        have otherActive := otherWitness.first.active
        rw [otherWitness.numbered] at otherActive
        have old := congrArg Prod.fst
          (ParentFactorFiber.old_packet (OracleProgram.runPrefix position ambient) reference other (fiber.trans same.symm))
        rw [old, active] at otherActive
        have key := (OracleProgram.Program.read.inj (Sum.inl.inj otherActive)).1
        subst otherInput
        exact ⟨good, ⟨otherWitness⟩⟩)
    exact cover.trans (scalar_healing_good_conditional_le ambient world params geometry dummy position input)
  · have cover := FactorPosteriorMismatch.conditional_mono replay world event (fun _ => False)
      (fun other same hit => attained ⟨other, same, hit⟩)
    exact cover.trans (by simp)

/-- Only an active first positive read of a scalar key incurs a charge. -/
def scalarHealingEligible {A : Type} (packet : (Program A ⊕ A) × List NativeTranscript.Observation) : Prop :=
  match packet.1 with
  | .inl (.read input _ count _) =>
    0 < count ∧ (NativeBabyBearScalarKey.parse input).isSome ∧ CausalStreamExposure.seen packet.2 input = false
  | _ => False

theorem ScalarHealingAt.eligible {A : Type} {ambient : Program A} {world : World}
    {params : Parameters} {geometry : ScalarHealingGeometry params} {dummy : Digest}
    {position : ℕ} {input : Input}
    (witness : ScalarHealingAt ambient world params geometry dummy position input) :
    scalarHealingEligible (OracleProgram.runPrefix position ambient world).run := by
  rw [← witness.numbered]
  unfold scalarHealingEligible
  rw [witness.first.active]
  simp only [witness.parsed, Option.isSome_some, witness.first.fresh, and_true]
  exact witness.first.positive

def scalarHealingScore {A : Type} (packet : (Program A ⊕ A) × List NativeTranscript.Observation) : ENNReal := by
  classical
  exact if scalarHealingEligible packet then (4 : ENNReal) / (NativeFields.babyBearModulus ^ 6 : ℕ) else 0

open MeasureTheory ProbabilityTheory in
open OracleSpec OracleComp in
open InputIndexedOracle (law) in
/-- Sum the fixed-history bounds over the actual selecting packets. No
measurability assumption on the existential healing witness is needed. -/
theorem scalar_healing_le_first_read_charge {A : Type} (ambient : Program A)
    (params : Parameters) (geometry : ScalarHealingGeometry params) (dummy : Digest) :
    law {world | ScalarHealingGood ambient world dummy ∧
      ∃ position input, Nonempty (ScalarHealingAt ambient world params geometry dummy position input)} ≤
      ∫⁻ world, ∑' position : ℕ, scalarHealingScore (OracleProgram.runPrefix position ambient world).run ∂law := by
  let event (position : ℕ) := {world | ScalarHealingGood ambient world dummy ∧
    ∃ input, Nonempty (ScalarHealingAt ambient world params geometry dummy position input)}
  have indexed : {world | ScalarHealingGood ambient world dummy ∧
      ∃ position input, Nonempty (ScalarHealingAt ambient world params geometry dummy position input)} =
      ⋃ position, event position := by
    ext world
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, event]
    exact ⟨fun ⟨good, position, input, witness⟩ => ⟨position, good, input, witness⟩,
      fun ⟨position, good, input, witness⟩ => ⟨good, position, input, witness⟩⟩
  have perPosition (position : ℕ) :
      law (event position) ≤ ∫⁻ world, scalarHealingScore (OracleProgram.runPrefix position ambient world).run ∂law := by
    let past := OracleProgram.runPrefix position ambient
    let replay := ParentFactorFiber.replay (OracleProgram.prefix_replay position ambient)
    apply OracleFiberOuterBound.score_bound replay (event position) (fun packet => scalarHealingScore packet.1.1.1.1)
    intro world
    change (law[|{other | (ParentFactorFiber.extend past other).run =
      (ParentFactorFiber.extend past world).run}]) (event position) ≤ scalarHealingScore (past world).run
    unfold scalarHealingScore
    split
    · exact scalar_healing_position_conditional_le ambient world params geometry dummy position
    · rename_i ineligible
      have empty := FactorPosteriorMismatch.conditional_mono replay world (fun other => other ∈ event position)
        (fun _ => False) (by
          rintro other same ⟨_, input, ⟨witness⟩⟩
          have old := ParentFactorFiber.old_packet past world other same
          exact ineligible (old ▸ witness.eligible))
      exact empty.trans (by simp)
  rw [indexed, lintegral_tsum]
  · exact (measure_iUnion_le _).trans (tsum_le_tsum perPosition)
  · intro position
    exact (OracleExecutionLaw.score_measurable (OracleProgram.prefix_replay position ambient) scalarHealingScore).aemeasurable

/-- A budget covers distinct scalar stream keys, including partial reads
and candidate retries in executions that later reject. -/
def ScalarKeyBudget {A : Type} (program : Program A) (world : World) (cap : ℕ) : Prop :=
  ∃ keys : Finset Input, keys.card ≤ cap ∧ ∀ key offset raw,
    (NativeBabyBearScalarKey.parse key).isSome = true →
    raw ≠ [] → NativeTranscript.Observation.output key offset raw ∈ (run program world).run.2 →
    key ∈ keys

theorem ScalarKeyBudget.log {A : Type} (program : Program A) (world : World) :
    ScalarKeyBudget program world (run program world).run.2.length := by
  classical
  let readKey : NativeTranscript.Observation → Option Input
    | .output key _ _ => some key
    | _ => none
  refine ⟨((run program world).run.2.filterMap readKey).toFinset,
    (List.toFinset_card_le _).trans (List.length_filterMap_le _ _), ?_⟩
  intro key offset raw _ _ found
  exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨.output key offset raw, found, rfl⟩)

theorem ScalarKeyBudget.bind {A B : Type} (program : Program A) (next : A → Program B) (world : World)
    (first later : ℕ) (covered : ScalarKeyBudget program world first)
    (continuation : ScalarKeyBudget (next (run program world).run.1) world later) :
    ScalarKeyBudget (OracleProgram.bind program next) world (first + later) := by
  classical
  obtain ⟨keys, count, named⟩ := covered
  obtain ⟨more, size, observed⟩ := continuation
  refine ⟨keys ∪ more, (Finset.card_union_le _ _).trans (Nat.add_le_add count size), ?_⟩
  intro key offset raw parsed positive present
  rw [OracleProgram.run_bind, ObservationReplay.run_bind] at present
  rcases List.mem_append.mp present with earlier | later
  · exact Finset.mem_union_left _ (named key offset raw parsed positive earlier)
  · exact Finset.mem_union_right _ (observed key offset raw parsed positive later)

private theorem active_scalar_read_output {A : Type} (program : Program A) (world : World) (position : ℕ)
    (input : Input) (offset count : ℕ) (next : Input → Program A)
    (active : (OracleProgram.runPrefix position program world).run.1 = .inl (.read input offset count next)) :
    (run program world).run.2[position]? =
      some (.output input offset (InputIndexedOracle.bytes world input offset count)) := by
  induction program generalizing position with
  | pure value => cases position <;> contradiction
  | start key child ih =>
    cases position with
    | zero =>
      change Sum.inl (.start key child) = (Sum.inl (.read input offset count next) : Program A ⊕ A) at active
      cases active
    | succ pos => exact ih pos active
  | hash key child ih =>
    cases position with
    | zero =>
      change Sum.inl (.hash key child) = (Sum.inl (.read input offset count next) : Program A ⊕ A) at active
      cases active
    | succ pos => exact ih _ pos active
  | read key start bytes child ih =>
    cases position with
    | zero =>
      cases Sum.inl.inj active
      rfl
    | succ pos => exact ih _ pos active

private theorem scalarHealingEligible.output {A : Type} (program : Program A) (world : World) (position : ℕ)
    (eligible : scalarHealingEligible (OracleProgram.runPrefix position program world).run) :
    ∃ key offset raw, (NativeBabyBearScalarKey.parse key).isSome = true ∧ raw ≠ [] ∧
      (run program world).run.2[position]? = some (.output key offset raw) ∧
      CausalStreamExposure.seen ((run program world).run.2.take position) key = false := by
  unfold scalarHealingEligible at eligible
  split at eligible
  · rename_i key offset count next active
    obtain ⟨positive, parsed, fresh⟩ := eligible
    refine ⟨key, offset, InputIndexedOracle.bytes world key offset count, parsed, ?_,
      active_scalar_read_output program world position key offset count next active, ?_⟩
    · apply List.length_pos_iff.mp
      rw [InputIndexedOracle.bytes_length]
      exact positive
    · rwa [ReceiptProgramObservation.history] at fresh
  · contradiction

private theorem scalarHealing_output_unique (log : List NativeTranscript.Observation)
    (key : Input) (i j offset : ℕ) (raw : Input)
    (earlier : i < j) (positive : raw ≠ [])
    (atI : log[i]? = some (.output key offset raw))
    (fresh : CausalStreamExposure.seen (log.take j) key = false) : False := by
  have retained : (log.take j)[i]? = some (.output key offset raw) := by
    rwa [List.getElem?_take_of_lt earlier]
  have seen : CausalStreamExposure.seen (log.take j) key = true := by
    apply List.any_eq_true.mpr
    refine ⟨_, List.mem_of_getElem? retained, ?_⟩
    simp only [CausalStreamExposure.touches, true_and, decide_eq_true_eq]
    exact List.length_pos_iff.mpr positive
  rw [fresh] at seen
  contradiction

set_option maxHeartbeats 800000 in
/-- Charge each eligible position to a different observed scalar key. -/
theorem scalarHealingScore_le_budget {A : Type} (program : Program A) (world : World) (cap : ℕ)
    (budget : ScalarKeyBudget program world cap) :
    (∑' position : ℕ, scalarHealingScore (OracleProgram.runPrefix position program world).run) ≤
      ((4 : ENNReal) / (NativeFields.babyBearModulus ^ 6 : ℕ)) * cap := by
  classical
  obtain ⟨keys, size, covered⟩ := budget
  let log := (run program world).run.2
  let positions := (Finset.range log.length).filter
    (fun i => scalarHealingEligible (OracleProgram.runPrefix i program world).run)
  let key (i : ℕ) := match log[i]? with
    | some (.output stream _ _) => stream
    | _ => []
  have zeroOutside (i : ℕ) (outside : i ∉ positions) :
      scalarHealingScore (OracleProgram.runPrefix i program world).run = 0 := by
    unfold scalarHealingScore
    apply ite_eq_right
    intro eligible
    obtain ⟨_, _, _, _, _, present, _⟩ := scalarHealingEligible.output program world i eligible
    exact outside (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (List.getElem?_eq_some_iff.mp present).1, eligible⟩)
  have count : positions.card ≤ keys.card := by
    apply Finset.card_le_card_of_injOn key
    · intro i member
      obtain ⟨stream, offset, raw, parsed, positive, present, _⟩ :=
        scalarHealingEligible.output program world i (Finset.mem_filter.mp member).2
      change log[i]? = _ at present
      simpa only [key, present, Finset.mem_coe] using covered stream offset raw parsed positive (List.mem_of_getElem? present)
    · intro i inI j inJ equal
      obtain ⟨left, offI, rawI, _, positiveI, atI, freshI⟩ :=
        scalarHealingEligible.output program world i (Finset.mem_filter.mp inI).2
      obtain ⟨right, offJ, rawJ, _, positiveJ, atJ, freshJ⟩ :=
        scalarHealingEligible.output program world j (Finset.mem_filter.mp inJ).2
      change log[i]? = _ at atI
      change log[j]? = _ at atJ
      simp only [key, atI, atJ] at equal
      rw [← equal] at atJ freshJ
      rcases lt_trichotomy i j with before | same | after
      · exact False.elim (scalarHealing_output_unique log left i j offI rawI before positiveI atI freshJ)
      · exact same
      · exact False.elim (scalarHealing_output_unique log left j i offJ rawJ after positiveJ atJ freshI)
  rw [tsum_eq_sum (s := positions) zeroOutside]
  calc
    _ = ∑ _i ∈ positions, (4 : ENNReal) / (NativeFields.babyBearModulus ^ 6 : ℕ) := by
      apply Finset.sum_congr rfl
      intro i member
      exact ite_eq_left (Finset.mem_filter.mp member).2
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      gcongr
      exact_mod_cast count.trans size

theorem ScalarKeyBudget.weaken {A : Type} {program : Program A} {world : World} {cap larger : ℕ}
    (budget : ScalarKeyBudget program world cap) (le : cap ≤ larger) : ScalarKeyBudget program world larger := by
  obtain ⟨keys, size, covers⟩ := budget
  exact ⟨keys, size.trans le, covers⟩

theorem ScalarKeyBudget.pure {A : Type} (value : A) (world : World) : ScalarKeyBudget (.pure value) world 0 :=
  ⟨∅, by simp, fun _ _ _ _ _ present => False.elim (List.not_mem_nil present)⟩

open NativeBabyBearScalarBatch (Proof Terminal roundStep roundMessages roundBytes verifyRounds) in
open NativeScalarBatchWire (roundLabel challengeLabel) in
open NativeFields (babyBearModulus) in
/-- Candidate retries and receipt finalization still charge at most one
scalar key per round, even on a rejecting path. -/
theorem scalar_round_key_budget (proof : Proof) (fuel round : ℕ) (prior : Terminal) (world : World) :
    ScalarKeyBudget (roundStep proof fuel round prior) world 1 := by
  unfold roundStep
  split
  next inside =>
    split
    · exact ScalarKeyBudget.weaken (ScalarKeyBudget.pure none world) (by decide)
    next messages found =>
      split
      · let bound := NativeTranscript.appendBytes prior.transcript roundLabel (roundBytes ⟨round, inside⟩ messages)
        let pending := TypedFieldRequest.beginScalar babyBearModulus 6 31 bound challengeLabel
        let finish (status : NativeFieldVector.Status) : Program (Option Terminal) :=
          match status with
          | .suspended _ => .pure none
          | .finished state next =>
            let challenge := TypedFieldRequest.scalarValue NativeExtensionFields.babyBearBasis state.values
            .pure ((NativeBabyBearScalarBatch.update messages challenge).map
              fun expected => ⟨prior.point ++ [challenge], expected, next⟩)
        change ScalarKeyBudget (OracleProgram.bind pending (fun state =>
          OracleProgram.bind (NativeFieldVector.drive babyBearModulus fuel state) finish)) world 1
        rw [← NativeProgramComposition.bind_assoc]
        refine ⟨{(TypedFieldRequest.scalarPhase babyBearModulus 6 31 bound challengeLabel).pending.input},
          by simp, ?_⟩
        intro key offset raw parsed _ present
        rw [OracleProgram.run_bind, ObservationReplay.run_bind] at present
        simp only [show ∀ status, (run (finish status) world).run.2 = [] by intro status; cases status <;> rfl,
          List.append_nil] at present
        rcases NativeFieldObservationScope.request_output_key babyBearModulus fuel _ challengeLabel
          (1 * 6) world key raw offset present with field | ⟨consumed, receipt⟩
        · exact Finset.mem_singleton.mpr field
        · obtain ⟨view, decoded⟩ := Option.isSome_iff_exists.mp parsed
          have encoded := (NativeBabyBearScalarKey.parse_sound key view decoded).1
          exact False.elim (NativeTranscript.receipt_not_frame_stream consumed view.frames (receipt.symm.trans encoded))
      · exact ScalarKeyBudget.weaken (ScalarKeyBudget.pure none world) (by decide)
  · exact ScalarKeyBudget.weaken (ScalarKeyBudget.pure none world) (by decide)

theorem scalar_rounds_key_budget (proof : NativeBabyBearScalarBatch.Proof) (fuel count start : ℕ)
    (prior : NativeBabyBearScalarBatch.Terminal) (world : World) :
    ScalarKeyBudget (NativeBabyBearScalarBatch.verifyRounds proof fuel count start prior) world count := by
  induction count generalizing start prior with
  | zero => exact ScalarKeyBudget.pure _ world
  | succ count ih =>
    simp only [NativeBabyBearScalarBatch.verifyRounds]
    rw [Nat.add_comm count 1]
    apply ScalarKeyBudget.bind _ _ world 1 count (scalar_round_key_budget proof fuel start prior world)
    cases (run (NativeBabyBearScalarBatch.roundStep proof fuel start prior) world).run.1 with
    | none => exact ScalarKeyBudget.weaken (ScalarKeyBudget.pure none world) (Nat.zero_le _)
    | some next => exact ih (start + 1) next

/-- The checked statement determines the scalar verifier's budget, on both
accepting and rejecting executions. -/
theorem scalar_verify_key_budget (statement : NativeBabyBearScalarBatch.Statement)
    (proof : NativeBabyBearScalarBatch.Proof) (fuel : ℕ) (parent : Transcript) (world : World) :
    ScalarKeyBudget (NativeBabyBearScalarBatch.verify statement proof fuel parent) world
      ((statement.infos.val.head?.map (fun first => first.numVariables.val)).getD 0) := by
  unfold NativeBabyBearScalarBatch.verify
  split
  · cases statement.infos.val.head? with
    | none => exact ScalarKeyBudget.pure _ world
    | some first => exact scalar_rounds_key_budget proof fuel first.numVariables.val 0 _ world
  · exact ScalarKeyBudget.weaken (ScalarKeyBudget.pure _ world) (Nat.zero_le _)

theorem scalar_terminal_key_budget (statement : NativeBabyBearScalarBatch.Statement)
    (proof : NativeBabyBearScalarBatch.Proof) (fuel : ℕ) (parent : Transcript)
    (helperPadding sourcePadding sourceVars : ℕ)
    (helperFits : (6 + helperPadding) * (6 + helperPadding) < 2 ^ 64)
    (sourceFits : (6 + sourcePadding) * (6 + sourcePadding) < 2 ^ 64)
    (jobs : List NativeBabyBearLookupTerminal.Job) (advertised : List NativeFieldWire.BabyExtension)
    (values : List NativeBabyBearColumnAuthentication.Row) (world : World) :
    ScalarKeyBudget (NativeBabyBearLookupTerminal.prepareOpeningInputs statement proof fuel parent
      helperPadding sourcePadding sourceVars helperFits sourceFits jobs advertised values) world
      ((statement.infos.val.head?.map (fun first => first.numVariables.val)).getD 0) := by
  obtain ⟨keys, size, covers⟩ := scalar_verify_key_budget statement proof fuel parent world
  refine ⟨keys, size, ?_⟩
  intro key offset raw parsed nonempty observed
  apply covers key offset raw parsed nonempty
  simpa only [NativeBabyBearLookupTerminal.prepareOpeningInputs, OracleProgram.run_bind,
    ObservationReplay.run_bind, show ∀ value : Option (NativeBabyBearScalarBatch.Terminal ×
      NativeBabyBearLookupProjection.OpeningInputs (6 + sourcePadding)),
      (run (.pure value : Program _) world).run.2 = [] by intro value; rfl,
    List.append_nil] using observed

open NativeBabyBearLookupPrelude (Ready prepare_info_layout) in
theorem scalar_prelude_round_cap (n : Usize) (requests : NativePrefixCodec.Vector Request)
    (roots : NativePrefixCodec.Vector Digest) (lookupFuel equalityFuel : ℕ) (child : Transcript)
    (world : World) (ready : Ready)
    (accepted : (run (NativeBabyBearLookupPrelude.prepare n requests roots lookupFuel equalityFuel child)
      world).run.1 = some ready) :
    (ready.statement.infos.val.head?.map (fun first => first.numVariables.val)).getD 0 ≤ n.val := by
  rw [prepare_info_layout n requests roots lookupFuel equalityFuel child world ready accepted]
  cases ready.jobs with
  | nil => exact Nat.zero_le _
  | cons job rest => exact Nat.le_refl _

open NativeBabyBearLookupPrelude (prepareOpeningInputs) in
theorem scalar_prepareOpeningInputs_key_budget (params : Parameters)
    (data : Data) (child : Transcript) (world : World)
    (framed : NativeTranscriptFraming.Framed child)
    (rootsFit : (NativeRootMessage.encode data.roots.val data.roots.property).length < TranscriptFrame.lengthLimit) :
    ScalarKeyBudget (prepareOpeningInputs params.dimension data.requests data.roots
      params.lookupFuel params.equalityFuel params.scalarFuel child data.proof
      params.helperPadding params.sourcePadding params.sourceVariables params.helperFits params.sourceFits
      data.helperValues.val data.sourceValues.val) world params.dimension.val := by
  have prelude : ScalarKeyBudget (NativeBabyBearLookupPrelude.prepare params.dimension data.requests data.roots
      params.lookupFuel params.equalityFuel child) world 0 := by
    refine ⟨∅, by simp, ?_⟩
    intro key offset raw parsed _ observed
    rw [NativeBabyBearLookupPrelude.prepare_noScalar params.dimension data.requests data.roots params.lookupFuel
      params.equalityFuel child world framed rootsFit key offset raw observed] at parsed
    contradiction
  unfold prepareOpeningInputs
  rw [← Nat.zero_add params.dimension.val]
  apply ScalarKeyBudget.bind _ _ world 0 params.dimension.val prelude
  cases accepted : (run (NativeBabyBearLookupPrelude.prepare params.dimension data.requests data.roots
      params.lookupFuel params.equalityFuel child) world).run.1 with
  | none => exact ScalarKeyBudget.weaken (ScalarKeyBudget.pure _ world) (Nat.zero_le _)
  | some ready =>
    exact ScalarKeyBudget.weaken
      (scalar_terminal_key_budget ready.statement data.proof params.scalarFuel ready.transcript
        params.helperPadding params.sourcePadding params.sourceVariables params.helperFits params.sourceFits
        ready.jobs data.helperValues.val data.sourceValues.val world)
      (scalar_prelude_round_cap params.dimension data.requests data.roots params.lookupFuel
        params.equalityFuel child world ready accepted)

open NativeTranscript (Observation utf8) in
open NativeTranscriptFraming (Framed) in
open NativeSharedLookupChild (childLabel childContext) in
open NativeFields (babyBearModulus) in
/-- The fork reads only the seed, checkpoint and empty field receipt. -/
theorem scalar_fork_key_budget (parent : Transcript) (world : World) (framed : Framed parent) :
    ScalarKeyBudget (TypedTranscriptChild.forkCore babyBearModulus 6 31 parent childLabel childContext) world 0 := by
  let seeded := (NativeTranscript.forkChild world parent childLabel childContext).run.1
  let seedKey := NativeTranscript.requestInput (NativeTranscript.absorb parent 6 childLabel childContext)
    (utf8 "classical child seed") 64
  let checkpoint := (NativeTranscript.absorb seeded.1 8 (utf8 "parent checkpoint") []).input
  have seedClean : NativeBabyBearScalarKey.parse seedKey = none := by
    exact NativeBabyBearScalarKey.parse_none_of_absorb _
      (NativeTranscriptFraming.absorb parent framed 6 childLabel childContext (by constructor <;> decide +kernel))
      ⟨2, utf8 "classical child seed", TranscriptFrame.littleEndian 8 64⟩
      (by constructor <;> decide +kernel) (by decide +kernel)
  have checkpointClean : NativeBabyBearScalarKey.parse checkpoint = none :=
    NativeBabyBearScalarKey.parse_none_of_absorb seeded.1
      (NativeTranscriptFraming.of_extension framed
        (NativeChildParentFraming.fork_parent world parent childLabel childContext (by decide +kernel) (by decide +kernel)))
      ⟨8, utf8 "parent checkpoint", []⟩ (by constructor <;> decide +kernel) (by decide +kernel)
  refine ⟨∅, by simp, ?_⟩
  intro key offset raw parsed _ observed
  rw [TypedTranscriptChild.run_forkCore] at observed
  change Observation.output key offset raw ∈
    (NativeTranscript.query world seedKey 64).run.2 ++ (NativeTranscript.query world checkpoint 64).run.2 ++
      ([.start _] ++ (NativeTranscript.query world (utf8 "HasteBoots consumed field bytes v1") 64).run.2) at observed
  simp only [NativeTranscript.query, WriterT.run_mk, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false, reduceCtorEq, false_or] at observed
  rcases observed with seed | checkpointRead | receipt
  · rw [(Observation.output.inj seed).1, seedClean] at parsed
    contradiction
  · rw [(Observation.output.inj checkpointRead).1, checkpointClean] at parsed
    contradiction
  · rw [(Observation.output.inj receipt).1, ← List.append_nil (utf8 "HasteBoots consumed field bytes v1"),
      NativeBabyBearScalarKey.receipt_parse_none] at parsed
    contradiction

open NativeTranscript (Observation utf8) in
open NativeTranscriptFraming (Framed) in
open NativeSharedLookupChild (terminalLabel) in
theorem scalar_finish_key_budget (parent child : Transcript) (binding : TypedTranscriptChild.Binding) (world : World)
    (parentFramed : Framed parent) (frames : List TranscriptFrame.Frame)
    (encoded : child.input = TranscriptFrame.encodeMany frames)
    (valid : ∀ entry ∈ frames, TranscriptFrame.Valid entry)
    (terminal : Input) (terminalFits : terminal.length < TranscriptFrame.lengthLimit) :
    ScalarKeyBudget (TypedTranscriptChild.finish (some parent)
      ⟨some (NativeTranscript.appendBytes child terminalLabel terminal), some binding⟩) world 0 := by
  let terminalChild := NativeTranscript.appendBytes child terminalLabel terminal
  let checkpoint := (NativeTranscript.absorb parent 8 (utf8 "parent checkpoint") []).input
  let finishKey := NativeTranscript.requestInput terminalChild (utf8 "classical child finish") 64
  have checkpointClean : NativeBabyBearScalarKey.parse checkpoint = none :=
    NativeBabyBearScalarKey.parse_none_of_absorb parent parentFramed
      ⟨8, utf8 "parent checkpoint", []⟩ (by constructor <;> decide +kernel) (by decide +kernel)
  have finishClean : NativeBabyBearScalarKey.parse finishKey = none :=
    NativeBabyBearScalarKey.parse_none_of_absorb terminalChild
      (NativeTranscriptFraming.of_extension ⟨frames, encoded, valid⟩
        (NativeTranscriptExtension.absorb child 1 terminalLabel terminal
          ⟨by change terminalLabel.length < _; decide +kernel, terminalFits⟩))
      ⟨2, utf8 "classical child finish", TranscriptFrame.littleEndian 8 64⟩
      (by constructor <;> decide +kernel) (by decide +kernel)
  refine ⟨∅, by simp, ?_⟩
  intro key offset raw parsed _ observed
  have queryKey (requested : Input)
      (seen : Observation.output key offset raw ∈ (NativeTranscript.query world requested 64).run.2) :
      key = requested := by
    simp only [NativeTranscript.query, WriterT.run_mk, List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with impossible | output
    · cases impossible
    · exact (Observation.output.inj output).1
  rw [TypedTranscriptChild.run_finish] at observed
  simp only [TypedTranscriptChild.finishExecute] at observed
  split at observed
  · split at observed
    · split at observed
      · simp only [List.mem_append] at observed
        rcases observed with earlier | later
        · rw [queryKey checkpoint earlier, checkpointClean] at parsed
          contradiction
        · rw [queryKey finishKey later, finishClean] at parsed
          contradiction
      · rw [queryKey checkpoint observed, checkpointClean] at parsed
        contradiction
    · cases observed
  · cases observed

open NativeTranscriptFraming (Framed) in
open NativeBabyBearLookupChild (afterChild terminalBytes terminal_framed_of_preflight) in
private theorem scalar_afterChild_key_budget (params : Parameters) (data : Data) (parent bytes : Transcript)
    (binding : TypedTranscriptChild.Binding) (world : World)
    (parentFramed : Framed parent) (childFramed : Framed bytes)
    (rootsFit : (NativeRootMessage.encode data.roots.val data.roots.property).length < TranscriptFrame.lengthLimit)
    (statementFits : ∀ ready,
      (run (NativeBabyBearLookupPrelude.prepare params.dimension data.requests data.roots params.lookupFuel
        params.equalityFuel bytes) world).run.1 = some ready →
      (NativeBabyBearScalarBatch.statementBytes ready.statement).length < TranscriptFrame.lengthLimit)
    (roundFits : ∀ ready,
      (run (NativeBabyBearLookupPrelude.prepare params.dimension data.requests data.roots params.lookupFuel
        params.equalityFuel bytes) world).run.1 = some ready →
      NativeBabyBearScalarBatch.preflight ready.statement data.proof = true →
      ∀ index messages, NativeBabyBearScalarBatch.roundMessages index data.proof = some messages →
        (NativeBabyBearScalarBatch.roundBytes index messages).length < TranscriptFrame.lengthLimit)
    (terminalFits : (terminalBytes data.sourceValues data.helperValues).length < TranscriptFrame.lengthLimit) :
    ScalarKeyBudget (afterChild params data parent ⟨some bytes, some binding⟩) world params.dimension.val := by
  unfold afterChild
  dsimp only
  let prepare := NativeBabyBearLookupPrelude.prepareOpeningInputs params.dimension data.requests data.roots
    params.lookupFuel params.equalityFuel params.scalarFuel bytes data.proof
    params.helperPadding params.sourcePadding params.sourceVariables params.helperFits params.sourceFits
    data.helperValues.val data.sourceValues.val
  rw [← Nat.add_zero params.dimension.val]
  apply ScalarKeyBudget.bind prepare _ world _ 0
    (scalar_prepareOpeningInputs_key_budget params data bytes world childFramed rootsFit)
  cases prepared : (run prepare world).run.1 with
  | none => exact ScalarKeyBudget.pure _ world
  | some result =>
    rcases result with ⟨terminal, inputs⟩
    obtain ⟨frames, encoded, valid⟩ := terminal_framed_of_preflight params data bytes world childFramed rootsFit statementFits roundFits terminal inputs prepared
    apply ScalarKeyBudget.bind _ _ world 0 0
      (scalar_finish_key_budget parent terminal.transcript binding world parentFramed frames encoded valid _ terminalFits)
    split <;> exact ScalarKeyBudget.pure _ world

open NativeTranscriptFraming (Framed) in
open NativeSharedLookupChild (childLabel childContext) in
open NativeBabyBearColumnAuthentication (rowCodec) in
open NativeBabyBearLookupChild (afterChild program terminalBytes grouped multiplicities
  prepareParent prepareParent_extends forkedBytes fork_child_framed) in
theorem scalar_program_key_budget_of_preflight (params : Parameters) (data : Data) (parent : Transcript) (world : World)
    (framed : Framed parent)
    (groupFits : (grouped data.requests).length < TranscriptFrame.lengthLimit)
    (flatFits : (rowCodec.encode ⟨multiplicities data.requests, data.flatFits⟩).length < TranscriptFrame.lengthLimit)
    (rootsFit : (NativeRootMessage.encode data.roots.val data.roots.property).length < TranscriptFrame.lengthLimit)
    (statementFits : ∀ ready,
      (run (NativeBabyBearLookupPrelude.prepare params.dimension data.requests data.roots params.lookupFuel
        params.equalityFuel (forkedBytes data parent world)) world).run.1 = some ready →
      (NativeBabyBearScalarBatch.statementBytes ready.statement).length < TranscriptFrame.lengthLimit)
    (roundFits : ∀ ready,
      (run (NativeBabyBearLookupPrelude.prepare params.dimension data.requests data.roots params.lookupFuel
        params.equalityFuel (forkedBytes data parent world)) world).run.1 = some ready →
      NativeBabyBearScalarBatch.preflight ready.statement data.proof = true →
      ∀ index messages, NativeBabyBearScalarBatch.roundMessages index data.proof = some messages →
        (NativeBabyBearScalarBatch.roundBytes index messages).length < TranscriptFrame.lengthLimit)
    (terminalFits : (terminalBytes data.sourceValues data.helperValues).length < TranscriptFrame.lengthLimit) :
    ScalarKeyBudget (program params data parent) world params.dimension.val := by
  let prepared := prepareParent parent data.requests data.flatFits
  let seeded := (NativeTranscript.forkChild world prepared childLabel childContext).run.1
  let checkpoint := (NativeTranscript.checkpoint world seeded.1).run.1
  have preparedFramed := NativeTranscriptFraming.of_extension framed (prepareParent_extends parent data groupFits flatFits)
  have retainedFramed := NativeTranscriptFraming.of_extension preparedFramed
    (NativeChildParentFraming.fork_parent world prepared childLabel childContext (by decide +kernel) (by decide +kernel))
  unfold program
  rw [← Nat.zero_add params.dimension.val]
  apply ScalarKeyBudget.bind _ _ world 0 _ (scalar_fork_key_budget prepared world preparedFramed)
  rw [TypedTranscriptChild.run_forkCore]
  change ScalarKeyBudget (afterChild params data seeded.1
      ⟨some (forkedBytes data parent world), some ⟨seeded.1.profile, checkpoint, childLabel⟩⟩) world params.dimension.val
  exact scalar_afterChild_key_budget params data seeded.1 _ _ world retainedFramed (fork_child_framed prepared world)
    rootsFit statementFits roundFits terminalFits

open NativeTranscriptFraming (Framed) in
open NativeSharedLookupChild (childLabel childContext) in
open NativeBabyBearColumnAuthentication (rowCodec) in
open NativeBabyBearLookupChild (afterChild program terminalBytes grouped multiplicities
  prepareParent prepareParent_extends forkedBytes fork_child_framed) in
theorem scalar_program_key_budget (params : Parameters) (data : Data) (parent : Transcript) (world : World)
    (framed : Framed parent)
    (groupFits : (grouped data.requests).length < TranscriptFrame.lengthLimit)
    (flatFits : (rowCodec.encode ⟨multiplicities data.requests, data.flatFits⟩).length < TranscriptFrame.lengthLimit)
    (rootsFit : (NativeRootMessage.encode data.roots.val data.roots.property).length < TranscriptFrame.lengthLimit)
    (statementFits : ∀ ready,
      (run (NativeBabyBearLookupPrelude.prepare params.dimension data.requests data.roots params.lookupFuel
        params.equalityFuel (forkedBytes data parent world)) world).run.1 = some ready →
      (NativeBabyBearScalarBatch.statementBytes ready.statement).length < TranscriptFrame.lengthLimit)
    (roundFits : ∀ index messages, NativeBabyBearScalarBatch.roundMessages index data.proof = some messages →
      (NativeBabyBearScalarBatch.roundBytes index messages).length < TranscriptFrame.lengthLimit)
    (terminalFits : (terminalBytes data.sourceValues data.helperValues).length < TranscriptFrame.lengthLimit) :
    ScalarKeyBudget (program params data parent) world params.dimension.val :=
  scalar_program_key_budget_of_preflight params data parent world framed groupFits flatFits rootsFit statementFits
    (fun _ _ _ => roundFits) terminalFits

private theorem ScalarKeyBudget.excluding {A : Type} {program : Program A} {world : World}
    (excluded : ∀ key offset raw, Observation.output key offset raw ∈ (run program world).run.2 →
      NativeBabyBearScalarKey.parse key = none) :
    ScalarKeyBudget program world 0 := by
  refine ⟨∅, by simp, ?_⟩
  intro key offset raw parsed _ observed
  rw [excluded key offset raw observed] at parsed
  contradiction

private theorem ScalarKeyBudget.bind_zero {A B : Type} (program : Program A)
    (next : A → Program B) (world : World)
    (head : ScalarKeyBudget program world 0)
    (tail : ScalarKeyBudget (next (run program world).run.1) world 0) :
    ScalarKeyBudget (OracleProgram.bind program next) world 0 :=
  ScalarKeyBudget.bind program next world 0 0 head tail

theorem ScalarKeyBudget.hash {A : Type} (input : Input) (next : Digest → Program A) (world : World)
    (tail : ScalarKeyBudget (next (InputIndexedOracle.sha512 world input)) world 0) :
    ScalarKeyBudget (.hash input next) world 0 := by
  obtain ⟨keys, size, covered⟩ := tail
  refine ⟨keys, size, ?_⟩
  intro key offset raw parsed nonempty observed
  apply covered key offset raw parsed nonempty
  simpa only [run, ObservationReplay.hash, ObservationReplay.run_bind, WriterT.run_mk,
    List.singleton_append, List.mem_cons, reduceCtorEq, false_or] using observed

private theorem scalar_index_key_excluded (parent : Transcript) (label : Input) (domain count : Usize)
    (framed : NativeTranscriptFraming.Framed parent)
    (labelFits : label.length < TranscriptFrame.lengthLimit) :
    NativeBabyBearScalarKey.parse (NativePrequeryIndexLaw.requestInput parent label domain count) = none := by
  apply NativeBabyBearScalarKey.parse_none_of_absorb (NativeIndexRequest.prepare parent domain)
    (NativeTranscriptFraming.of_extension framed (NativePrimeIndexExtension.index_prepare parent domain))
    ⟨2, label, TranscriptFrame.littleEndian 8 (count.val * 8)⟩
  · refine ⟨labelFits, ?_⟩
    rw [TranscriptFrame.littleEndian_length]
    decide +kernel
  · intro same
    have kind : (2 : Fin 9) = 4 := congrArg TranscriptFrame.Frame.kind same
    contradiction

theorem scalar_prime_key_budget (prime fuel : ℕ) (parent : Transcript) (label : Input)
    (count : Usize) (world : World) (framed : NativeTranscriptFraming.Framed parent)
    (labelFits : label.length < TranscriptFrame.lengthLimit)
    (other : label ≠ NativeScalarBatchWire.challengeLabel) :
    ScalarKeyBudget (NativePrimeRequest.request prime fuel parent .vector label count) world 0 := by
  apply ScalarKeyBudget.excluding
  intro key offset raw observed
  rw [NativePrimeRequest.request_eq_collector] at observed
  rcases NativeFieldObservationScope.request_output_key prime fuel _ label count.val world key raw offset observed with
    pending | ⟨consumed, receipt⟩
  · rw [pending]
    apply NativeBabyBearScalarKey.parse_none_of_absorb (NativePrimeRequest.prepare parent .vector)
      (NativeTranscriptFraming.of_extension framed (NativePrimeIndexExtension.prime_prepare parent .vector))
      ⟨4, label, TranscriptFrame.littleEndian 16 prime ++ TranscriptFrame.littleEndian 8 count.val⟩
    · refine ⟨labelFits, ?_⟩
      simp only [List.length_append, TranscriptFrame.littleEndian_length]
      decide +kernel
    · intro same
      exact other (congrArg TranscriptFrame.Frame.label same)
  · rw [receipt]
    exact NativeBabyBearScalarKey.receipt_parse_none consumed

open NativeBrakedownParameters (Geometry) in
open NativeBabyBearColumnChecks (QueryPair) in
open NativeBabyBearColumnAuthentication (Column Row) in
open NativeBabyBearSingleOpening (Responses bindResponses responsesCodec verifyResponsesTranscript
  verifyResponsesTranscript_run bindResponses_extends) in
private theorem scalar_single_responses_key_budget (g : Geometry) (width coefficientBlocks left : ℕ)
    (query : List (QueryPair width)) (claim : Row) (raw : Responses)
    (random : List NativeFieldRepresentation.BabyWord) (parent : Transcript) (count domain : Usize)
    (root : Digest) (columns : List Column) (world : World) (framed : NativeTranscriptFraming.Framed parent)
    (responseFits : (responsesCodec.encode raw).length < TranscriptFrame.lengthLimit) :
    ScalarKeyBudget (verifyResponsesTranscript g width coefficientBlocks left query claim raw random parent
      count domain root columns) world 0 := by
  apply ScalarKeyBudget.excluding
  intro key offset bytes observed
  have before := NativeTranscriptFraming.of_extension framed (bindResponses_extends parent raw responseFits)
  have logged := congrArg Prod.snd
    (verifyResponsesTranscript_run g width coefficientBlocks left query claim raw random parent count domain root columns world)
  dsimp only at logged
  have same := ClosedByteMachineBabyBearFieldWork.singleResponses_output_key g width coefficientBlocks left
    query claim raw random parent count domain root columns world key offset bytes (logged ▸ observed)
  rw [same]
  exact scalar_index_key_excluded _ NativeGoldPcsColumns.label domain count before (by decide +kernel)

open NativeFields (babyBearModulus) in
open NativeBabyBearColumnChecks (RawQuery admitCode) in
open NativeBabyBearColumnAuthentication (Column Row) in
open NativeBabyBearSingleOpening (Responses verifyFromParametersTranscript random bindQuery
  bindQuery_extends queryBytes responsesCodec) in
theorem scalar_single_opening_key_budget (parameters : BatchParameters) (fuel : ℕ)
    (query : RawQuery) (claim : Row) (raw : Responses) (parent : Transcript) (root : Digest)
    (columns : List Column) (world : World) (framed : NativeTranscriptFraming.Framed parent)
    (queryFits : (queryBytes root query claim).length < TranscriptFrame.lengthLimit)
    (responseFits : (responsesCodec.encode raw).length < TranscriptFrame.lengthLimit) :
    ScalarKeyBudget (verifyFromParametersTranscript parameters fuel query claim raw parent root columns) world 0 := by
  unfold verifyFromParametersTranscript
  split
  · split
    · exact ScalarKeyBudget.pure _ world
    next g built =>
      split
      · split
        · exact ScalarKeyBudget.pure _ world
        next checked parsed =>
          apply ScalarKeyBudget.hash _ _ world
          let bound := bindQuery parent (InputIndexedOracle.sha512 world (contextInput parameters)) root query claim
          have boundFramed : NativeTranscriptFraming.Framed bound :=
            NativeTranscriptFraming.of_extension framed (bindQuery_extends parent _ root query claim queryFits)
          let sample := random g fuel bound
          apply ScalarKeyBudget.bind_zero sample _ world
            (scalar_prime_key_budget babyBearModulus fuel bound NativeBabyBearSingleFieldInput.label
              g.randomCount world boundFramed (by decide +kernel) (by decide +kernel))
          cases finished : (run sample world).run.1 with
          | suspended => exact ScalarKeyBudget.pure _ world
          | finished state next =>
            have extended := NativePrimeIndexExtension.prime_finished babyBearModulus fuel bound .vector
              NativeBabyBearSingleFieldInput.label g.randomCount world (by decide +kernel) state next finished
            exact scalar_single_responses_key_budget g _ _ _ checked claim raw _ next _ _ root columns world
              (NativeTranscriptFraming.of_extension boundFramed extended) responseFits
      · exact ScalarKeyBudget.pure _ world
  · exact ScalarKeyBudget.pure _ world

open NativeTranscript (utf8) in
open NativeBrakedownParameters (Geometry) in
open NativeBabyBearColumnAuthentication (Column) in
open NativeBabyBearColumnChecks (QueryPair RawBatchResponses bindBatchResponses batchResponsesCodec) in
open NativeBabyBearBatchTranscript (verifyBatchTranscript verifyBatchTranscript_run) in
private theorem scalar_batch_responses_key_budget (g : Geometry) (coefficientBlocks left : ℕ) {width : ℕ}
    (queries : List (List (QueryPair width))) (random : List NativeFieldRepresentation.BabyWord)
    (raw : RawBatchResponses) (parent : Transcript) (domain count : Usize)
    (root : Digest) (columns : List Column) (world : World) (framed : NativeTranscriptFraming.Framed parent)
    (responseFits : (batchResponsesCodec.encode raw).length < TranscriptFrame.lengthLimit) :
    ScalarKeyBudget (verifyBatchTranscript g coefficientBlocks left queries random raw parent
      domain count root columns) world 0 := by
  apply ScalarKeyBudget.excluding
  intro key offset bytes observed
  have before : NativeTranscriptFraming.Framed (bindBatchResponses parent raw) :=
    NativeTranscriptFraming.absorb parent framed 1 (utf8 "mw batch linear responses") _
      ⟨by change (utf8 "mw batch linear responses").length < _; decide +kernel, responseFits⟩
  have logged := congrArg Prod.snd
    (verifyBatchTranscript_run g coefficientBlocks left queries random raw parent domain count root columns world)
  dsimp only at logged
  have same := ClosedByteMachineBabyBearFieldWork.batch_output_key g coefficientBlocks left
    queries random raw parent domain count root columns world key offset bytes (logged ▸ observed)
  rw [same]
  exact scalar_index_key_excluded _ NativeGoldPcsColumns.label domain count before (by decide +kernel)

open NativeTranscript (utf8) in
open NativeFields (babyBearModulus) in
open NativeBabyBearColumnAuthentication (Column) in
open NativeBabyBearColumnChecks (BatchQueries BatchClaims RawBatchResponses batchResponsesCodec admitCode
  bindBatchQueries batchRandom interpretBatch) in
open NativeBabyBearBatchTranscript (verifyFromParametersTranscript verifyBatchClaimsTranscript
  verifyBoundBatchTranscript) in
theorem scalar_source_opening_key_budget (parameters : BatchParameters) (fuel : ℕ)
    (queries : BatchQueries) (claims : BatchClaims) (raw : RawBatchResponses) (parent : Transcript)
    (root : Digest) (columns : List Column) (world : World) (framed : NativeTranscriptFraming.Framed parent)
    (batchFits : ∀ context, (NativeBabyBearBatchRoot.frame context root queries claims).message.length <
      TranscriptFrame.lengthLimit)
    (responseFits : (batchResponsesCodec.encode raw).length < TranscriptFrame.lengthLimit) :
    ScalarKeyBudget (verifyFromParametersTranscript parameters fuel queries claims raw parent root columns) world 0 := by
  unfold verifyFromParametersTranscript
  split
  · split
    · exact ScalarKeyBudget.pure _ world
    next g built =>
      apply ScalarKeyBudget.hash _ _ world
      let context := InputIndexedOracle.sha512 world (contextInput parameters)
      unfold verifyBatchClaimsTranscript
      split
      · exact ScalarKeyBudget.pure _ world
      next checked parsed =>
        apply ScalarKeyBudget.bind_zero _ _ world
        swap
        · exact ScalarKeyBudget.pure _ world
        unfold verifyBoundBatchTranscript
        split
        · exact ScalarKeyBudget.pure _ world
        · rw [parsed]
          let bound := bindBatchQueries parent context root queries claims
          have boundFramed : NativeTranscriptFraming.Framed bound :=
            NativeTranscriptFraming.absorb parent framed 1 (utf8 "mw batched row-code v1") _
              ⟨by change (utf8 "mw batched row-code v1").length < _; decide +kernel, batchFits context⟩
          let sample := batchRandom g fuel bound
          apply ScalarKeyBudget.bind_zero sample _ world
            (scalar_prime_key_budget babyBearModulus fuel bound (utf8 "mw batch random linear test")
              g.randomCount world boundFramed (by decide +kernel) (by decide +kernel))
          cases finished : (run sample world).run.1 with
          | suspended => exact ScalarKeyBudget.pure _ world
          | finished state next =>
            have extended := NativePrimeIndexExtension.prime_finished babyBearModulus fuel bound .vector
              (utf8 "mw batch random linear test") g.randomCount world (by decide +kernel) state next finished
            exact scalar_batch_responses_key_budget g _ _ checked _ raw next _ _ root columns world
              (NativeTranscriptFraming.of_extension boundFramed extended) responseFits
  · exact ScalarKeyBudget.pure _ world

open NativeBabyBearColumnChecks (RawQuery) in
open NativeBabyBearSingleOpening (HelperOpening queryBytes responsesCodec verifyHelperLoop verifyFromParametersTranscript
  verifyFromParametersTranscript_extends) in
private theorem scalar_helper_loop_key_budget (parameters : BatchParameters) (fuel : ℕ) (query : RawQuery)
    (items : List HelperOpening) (parent : Transcript) (world : World)
    (framed : NativeTranscriptFraming.Framed parent)
    (fits : ∀ item ∈ items, (queryBytes item.root query item.claim).length < TranscriptFrame.lengthLimit ∧
      (responsesCodec.encode item.responses).length < TranscriptFrame.lengthLimit) :
    ScalarKeyBudget (verifyHelperLoop parameters fuel query items parent) world 0 := by
  induction items generalizing parent with
  | nil => exact ScalarKeyBudget.pure _ world
  | cons item rest ih =>
    obtain ⟨queryFits, responseFits⟩ := fits item List.mem_cons_self
    let first := verifyFromParametersTranscript parameters fuel query item.claim item.responses parent item.root item.columns
    apply ScalarKeyBudget.bind_zero first _ world
      (scalar_single_opening_key_budget parameters fuel query item.claim item.responses parent item.root
        item.columns world framed queryFits responseFits)
    cases accepted : (run first world).run.1 with
    | none => exact ScalarKeyBudget.pure _ world
    | some next =>
      have extended := verifyFromParametersTranscript_extends parameters fuel query item.claim item.responses parent
        item.root item.columns world next queryFits responseFits accepted
      exact ih next (NativeTranscriptFraming.of_extension framed extended)
        (fun later member => fits later (List.mem_cons_of_mem _ member))

open NativeDeferredOpeningBatch (State) in
open NativeBabyBearBatchTranscript (SourceOpening SourceFramesFit sourceQueries sourceClaims sourceRoot
  verifySourceLoop verifyFromParametersTranscript verifyFromParametersTranscript_extends) in
private theorem scalar_source_loop_key_budget (state : State) (parameters : Fin state.sources.val.length → BatchParameters)
    (fuel : ℕ) (groups : List (Fin (NativeSourceRegistry.groupCount state.sources)))
    (openings : List SourceOpening) (fits : SourceFramesFit state openings)
    (parent : Transcript) (framed : NativeTranscriptFraming.Framed parent) (world : World) :
    ScalarKeyBudget (verifySourceLoop state parameters fuel groups openings parent) world 0 := by
  induction groups generalizing openings parent with
  | nil => cases openings <;> exact ScalarKeyBudget.pure _ world
  | cons group rest ih =>
    cases openings with
    | nil => exact ScalarKeyBudget.pure _ world
    | cons opening openings =>
      cases queries : sourceQueries state group with
      | none =>
        simp only [verifySourceLoop, queries]
        exact ScalarKeyBudget.pure _ world
      | some query =>
        cases claims : sourceClaims state group with
        | none =>
          simp only [verifySourceLoop, queries, claims]
          exact ScalarKeyBudget.pure _ world
        | some claim =>
          simp only [verifySourceLoop, queries, claims]
          let params := parameters (NativeSourceRegistry.representative state.sources group)
          let first := verifyFromParametersTranscript params fuel query claim opening.responses parent
            (sourceRoot state group) opening.columns
          obtain ⟨queryFits, responseFits⟩ := fits group query claim opening List.mem_cons_self queries claims
          apply ScalarKeyBudget.bind_zero first _ world
            (scalar_source_opening_key_budget params fuel query claim opening.responses parent (sourceRoot state group)
              opening.columns world framed queryFits responseFits)
          cases result : (run first world).run.1 with
          | none => exact ScalarKeyBudget.pure _ world
          | some next =>
            have extended := verifyFromParametersTranscript_extends params fuel query claim opening.responses
              parent (sourceRoot state group) opening.columns world next queryFits responseFits result
            exact ih openings (fun group query claim item member => fits group query claim item
              (List.mem_cons_of_mem _ member)) next (NativeTranscriptFraming.of_extension framed extended)

open NativeDeferredOpeningBatch (State usedGroups sealBatch) in
open NativeBabyBearBatchTranscript (SourceOpening SourceFramesFit verifySourceRegistry seal_extends) in
private theorem scalar_source_registry_key_budget (state : State) (parameters : Fin state.sources.val.length → BatchParameters)
    (fuel : ℕ) (openings : List SourceOpening) (fits : SourceFramesFit state openings)
    (framed : NativeTranscriptFraming.Framed state.parent) (world : World) :
    ScalarKeyBudget (verifySourceRegistry state parameters fuel openings) world 0 := by
  unfold verifySourceRegistry
  dsimp only
  cases sealed : (sealBatch state openings.length).2 with
  | error => exact ScalarKeyBudget.pure _ world
  | ok value =>
    cases value
    exact scalar_source_loop_key_budget state parameters fuel (usedGroups state) openings fits
      (sealBatch state openings.length).1.parent
      (NativeTranscriptFraming.of_extension framed (seal_extends state openings.length sealed)) world

open NativeDeferredOpeningBatch (State) in
open NativeBabyBearColumnChecks (RawQuery) in
open NativeBabyBearColumnAuthentication (Column Row) in
open NativeBabyBearSingleOpening (Responses checkedHelperItems verifySharedHelpers verifySharedHelpers_extends
  queryBytes responsesCodec) in
open NativeBabyBearBatchTranscript (SourceOpening SourceFramesFit verifyLookupSources verifySharedLookupOpenings
  LookupClaimFramesFit collectSourceClaims collectSourceClaims_extends collectSourceClaims_noOutput) in
theorem scalar_shared_openings_key_budget (helper : BatchParameters) (helperFuel : ℕ) (helperQuery : RawQuery)
    (repetitions : List ℕ) (roots : List Digest) (helperClaims : List Row)
    (helpers : List (Responses × List Column))
    (helperFits : ∀ items, checkedHelperItems repetitions roots helperClaims helpers = some items →
      ∀ item ∈ items, (queryBytes item.root helperQuery item.claim).length < TranscriptFrame.lengthLimit ∧
        (responsesCodec.encode item.responses).length < TranscriptFrame.lengthLimit)
    (state : State) (parameters : ℕ → BatchParameters) (sourceFuel : ℕ)
    (requests : NativePrefixCodec.Vector NativeLookupRequestWire.Request)
    (sourceQuery : RawQuery) (sourceValues : NativePrefixCodec.Vector Row) (openings : List SourceOpening)
    (sourceFits : LookupClaimFramesFit sourceQuery sourceValues)
    (framed : NativeTranscriptFraming.Framed state.parent) (world : World)
    (batchFits : ∀ parent after,
      (run (collectSourceClaims { state with parent := parent } parameters requests sourceQuery sourceValues) world).run.1 =
        some after → SourceFramesFit after.state openings) :
    ScalarKeyBudget (verifySharedLookupOpenings helper helperFuel helperQuery repetitions roots helperClaims helpers
      state parameters sourceFuel requests sourceQuery sourceValues openings) world 0 := by
  let first := verifySharedHelpers helper helperFuel helperQuery repetitions roots helperClaims helpers state.parent
  have initial : ScalarKeyBudget first world 0 := by
    unfold first verifySharedHelpers
    split
    · exact ScalarKeyBudget.pure _ world
    next items built =>
      exact scalar_helper_loop_key_budget helper helperFuel helperQuery items state.parent world framed (helperFits items built)
  unfold verifySharedLookupOpenings
  apply ScalarKeyBudget.bind_zero first _ world initial
  cases accepted : (run first world).run.1 with
  | none => exact ScalarKeyBudget.pure _ world
  | some parent =>
    have extended := verifySharedHelpers_extends helper helperFuel helperQuery repetitions roots helperClaims
      helpers state.parent world parent helperFits accepted
    let next := { state with parent := parent }
    let collect := collectSourceClaims next parameters requests sourceQuery sourceValues
    have collectBudget : ScalarKeyBudget collect world 0 :=
      ScalarKeyBudget.excluding (fun key offset raw observed =>
        (collectSourceClaims_noOutput next parameters requests sourceQuery sourceValues world key offset raw observed).elim)
    unfold verifyLookupSources
    apply ScalarKeyBudget.bind_zero collect _ world collectBudget
    cases collected : (run collect world).run.1 with
    | none => exact ScalarKeyBudget.pure _ world
    | some after =>
      have claimsExtended := collectSourceClaims_extends next parameters requests sourceQuery sourceValues
        after world sourceFits collected
      exact scalar_source_registry_key_budget after.state (fun slot => parameters slot.val) sourceFuel openings
        (batchFits parent after collected) (NativeTranscriptFraming.of_extension framed (extended.trans claimsExtended)) world

private theorem acceptedPrepare_dimension_lt (params : Parameters) (helper : BatchParameters)
    (registry : Registry) (data : Data) (helperOpenings : ℕ) (parent : Transcript) (world : World)
    (state : NativeDeferredOpeningBatch.State)
    (accepted : (run (prepare params helper registry data helperOpenings parent) world).run.1 = some state) :
    params.dimension.val < 64 := by
  have checked := (prepare_checked params helper registry data helperOpenings parent world state accepted).1
  unfold geometry at checked
  cases head : registry.val.head? with
  | none => rw [head] at checked; contradiction
  | some first =>
    rw [head] at checked
    dsimp only at checked
    simp only [Bool.and_eq_true, decide_eq_true_eq] at checked
    have same : params.dimension.val = first.parameters.numVariables.val + Nat.log2 first.parameters.width.val := by
      tauto
    rw [same]
    tauto

open NativeBabyBearLookupChild (grouped multiplicities forkedBytes terminalBytes wireRequests program_extends) in
open NativeBabyBearColumnAuthentication (Column rowCodec) in
open NativeBabyBearBatchTranscript (SourceOpening) in
/-- Only the scalar rounds contribute keys in the registered lookup verifier. -/
theorem scalar_registered_key_budget_of_preflight (params : Parameters) (helper : BatchParameters) (registry : Registry)
    (data : Data) (parent : Transcript) (helperFuel sourceFuel : ℕ)
    (helpers : List (NativeBabyBearSingleOpening.Responses × List Column))
    (openings : List SourceOpening) (world : World)
    (framed : NativeTranscriptFraming.Framed parent) (prepareFits : PrepareFramesFit data registry)
    (groupFits : (grouped data.requests).length < TranscriptFrame.lengthLimit)
    (flatFits : (rowCodec.encode ⟨multiplicities data.requests, data.flatFits⟩).length < TranscriptFrame.lengthLimit)
    (rootsFit : (NativeRootMessage.encode data.roots.val data.roots.property).length < TranscriptFrame.lengthLimit)
    (statementFits : ∀ state ready,
      (run (prepare params helper registry data helpers.length parent) world).run.1 = some state →
      (run (NativeBabyBearLookupPrelude.prepare params.dimension data.requests data.roots params.lookupFuel
        params.equalityFuel (forkedBytes data state.parent world)) world).run.1 = some ready →
      (NativeBabyBearScalarBatch.statementBytes ready.statement).length < TranscriptFrame.lengthLimit)
    (roundFits : ∀ state ready,
      (run (prepare params helper registry data helpers.length parent) world).run.1 = some state →
      (run (NativeBabyBearLookupPrelude.prepare params.dimension data.requests data.roots params.lookupFuel
        params.equalityFuel (forkedBytes data state.parent world)) world).run.1 = some ready →
      NativeBabyBearScalarBatch.preflight ready.statement data.proof = true →
      ∀ index messages, NativeBabyBearScalarBatch.roundMessages index data.proof = some messages →
        (NativeBabyBearScalarBatch.roundBytes index messages).length < TranscriptFrame.lengthLimit)
    (terminalFits : (terminalBytes data.sourceValues data.helperValues).length < TranscriptFrame.lengthLimit)
    (openingFits : ∀ state requests finished,
      (run (prepare params helper registry data helpers.length parent) world).run.1 = some state →
      NativeBabyBearLookupChild.wireRequests data.requests = some requests →
      (run (NativeBabyBearLookupChild.program params data state.parent) world).run.1 = some finished →
      (∀ items, NativeBabyBearSingleOpening.checkedHelperItems (data.requests.val.map Request.repetitions)
        data.roots.val finished.inputs.helperClaims helpers = some items →
        ∀ item ∈ items, (NativeBabyBearSingleOpening.queryBytes item.root finished.inputs.helperQuery item.claim).length <
          TranscriptFrame.lengthLimit ∧
          (NativeBabyBearSingleOpening.responsesCodec.encode item.responses).length < TranscriptFrame.lengthLimit) ∧
      NativeBabyBearBatchTranscript.LookupClaimFramesFit finished.inputs.source.query data.sourceValues ∧
      (∀ next after,
        (run (NativeBabyBearBatchTranscript.collectSourceClaims { state with parent := next }
          (fun slot => ((registry.val[slot]?).map Source.parameters).getD helper)
          requests finished.inputs.source.query data.sourceValues) world).run.1 = some after →
        NativeBabyBearBatchTranscript.SourceFramesFit after.state openings)) :
    ScalarKeyBudget (verify params helper registry data parent helperFuel sourceFuel helpers openings)
      world (min params.dimension.val 63) := by
  have preflight : ScalarKeyBudget (prepare params helper registry data helpers.length parent) world 0 := by
    refine ⟨∅, by simp, ?_⟩
    intro key offset raw _ _ observed
    exact (prepare_noOutput params helper registry data helpers.length parent world key offset raw observed).elim
  unfold verify
  rw [← Nat.zero_add (min params.dimension.val 63)]
  apply ScalarKeyBudget.bind _ _ world 0 _ preflight
  cases prepared : (run (prepare params helper registry data helpers.length parent) world).run.1 with
  | none => exact ScalarKeyBudget.weaken (ScalarKeyBudget.pure _ world) (Nat.zero_le _)
  | some state =>
    have dimension := acceptedPrepare_dimension_lt params helper registry data helpers.length parent world state prepared
    rw [Nat.min_eq_left (by omega : params.dimension.val ≤ 63)]
    have stateFramed := NativeTranscriptFraming.of_extension framed
      (prepare_extends params helper registry data helpers.length parent world state prepareFits prepared)
    simp only [Option.elim_some, NativeBabyBearLookupChild.verify]
    cases wire : wireRequests data.requests with
    | none => exact ScalarKeyBudget.weaken (ScalarKeyBudget.pure _ world) (Nat.zero_le _)
    | some requests =>
      rw [← Nat.add_zero params.dimension.val]
      apply ScalarKeyBudget.bind _ _ world params.dimension.val 0
        (scalar_program_key_budget_of_preflight params data state.parent world stateFramed groupFits flatFits rootsFit
          (fun ready => statementFits state ready prepared) (fun ready => roundFits state ready prepared) terminalFits)
      cases result : (run (NativeBabyBearLookupChild.program params data state.parent) world).run.1 with
      | none => exact ScalarKeyBudget.weaken (ScalarKeyBudget.pure _ world) (Nat.zero_le _)
      | some finished =>
        obtain ⟨helperFits, sourceFits, batchFits⟩ := openingFits state requests finished prepared wire result
        have extended := program_extends params data state.parent world finished groupFits flatFits result
        exact scalar_shared_openings_key_budget helper helperFuel finished.inputs.helperQuery
          (data.requests.val.map Request.repetitions) data.roots.val finished.inputs.helperClaims helpers helperFits
          { state with parent := finished.parent }
          (fun slot => ((registry.val[slot]?).map Source.parameters).getD helper) sourceFuel requests
          finished.inputs.source.query data.sourceValues openings sourceFits
          (NativeTranscriptFraming.of_extension stateFramed extended) world batchFits

open NativeBabyBearLookupChild (grouped multiplicities forkedBytes terminalBytes wireRequests program_extends) in
open NativeBabyBearColumnAuthentication (Column rowCodec) in
open NativeBabyBearBatchTranscript (SourceOpening) in
/-- Only the scalar rounds contribute keys in the registered lookup verifier. -/
theorem scalar_registered_key_budget (params : Parameters) (helper : BatchParameters) (registry : Registry)
    (data : Data) (parent : Transcript) (helperFuel sourceFuel : ℕ)
    (helpers : List (NativeBabyBearSingleOpening.Responses × List Column))
    (openings : List SourceOpening) (world : World)
    (framed : NativeTranscriptFraming.Framed parent) (prepareFits : PrepareFramesFit data registry)
    (groupFits : (grouped data.requests).length < TranscriptFrame.lengthLimit)
    (flatFits : (rowCodec.encode ⟨multiplicities data.requests, data.flatFits⟩).length < TranscriptFrame.lengthLimit)
    (rootsFit : (NativeRootMessage.encode data.roots.val data.roots.property).length < TranscriptFrame.lengthLimit)
    (statementFits : ∀ state ready,
      (run (prepare params helper registry data helpers.length parent) world).run.1 = some state →
      (run (NativeBabyBearLookupPrelude.prepare params.dimension data.requests data.roots params.lookupFuel
        params.equalityFuel (forkedBytes data state.parent world)) world).run.1 = some ready →
      (NativeBabyBearScalarBatch.statementBytes ready.statement).length < TranscriptFrame.lengthLimit)
    (roundFits : ∀ index messages, NativeBabyBearScalarBatch.roundMessages index data.proof = some messages →
      (NativeBabyBearScalarBatch.roundBytes index messages).length < TranscriptFrame.lengthLimit)
    (terminalFits : (terminalBytes data.sourceValues data.helperValues).length < TranscriptFrame.lengthLimit)
    (openingFits : ∀ state requests finished,
      (run (prepare params helper registry data helpers.length parent) world).run.1 = some state →
      NativeBabyBearLookupChild.wireRequests data.requests = some requests →
      (run (NativeBabyBearLookupChild.program params data state.parent) world).run.1 = some finished →
      (∀ items, NativeBabyBearSingleOpening.checkedHelperItems (data.requests.val.map Request.repetitions)
        data.roots.val finished.inputs.helperClaims helpers = some items →
        ∀ item ∈ items, (NativeBabyBearSingleOpening.queryBytes item.root finished.inputs.helperQuery item.claim).length <
          TranscriptFrame.lengthLimit ∧
          (NativeBabyBearSingleOpening.responsesCodec.encode item.responses).length < TranscriptFrame.lengthLimit) ∧
      NativeBabyBearBatchTranscript.LookupClaimFramesFit finished.inputs.source.query data.sourceValues ∧
      (∀ next after,
        (run (NativeBabyBearBatchTranscript.collectSourceClaims { state with parent := next }
          (fun slot => ((registry.val[slot]?).map Source.parameters).getD helper)
          requests finished.inputs.source.query data.sourceValues) world).run.1 = some after →
        NativeBabyBearBatchTranscript.SourceFramesFit after.state openings)) :
    ScalarKeyBudget (verify params helper registry data parent helperFuel sourceFuel helpers openings)
      world (min params.dimension.val 63) :=
  scalar_registered_key_budget_of_preflight params helper registry data parent helperFuel sourceFuel helpers openings world framed
    prepareFits groupFits flatFits rootsFit statementFits (fun _ _ _ _ _ => roundFits) terminalFits openingFits

open MeasureTheory ProbabilityTheory in
open OracleSpec OracleComp in
open InputIndexedOracle (law) in
open ClosedByteMachine (Instruction Tape take initialise State) in
/-- The closed attacker pays for every one of its observations. The
verifier contributes only its separate budget of distinct scalar keys. -/
theorem scalar_healing_le_work {B : Type} (code : List Instruction) (publicData : Input)
    (privateData : Tape → Input) (fuel verificationBudget : ℕ) (verify : State → Program B)
    (params : Parameters) (geometry : ScalarHealingGeometry params) (dummy : Digest)
    (covered : ∀ world, ScalarKeyBudget
      (verify (run (take code publicData fuel (initialise code privateData)) world).run.1) world verificationBudget) :
    let ambient := OracleProgram.bind (take code publicData fuel (initialise code privateData)) verify
    law {world | ScalarHealingGood ambient world dummy ∧
      ∃ position input, Nonempty (ScalarHealingAt ambient world params geometry dummy position input)} ≤
      ((4 : ENNReal) / (NativeFields.babyBearModulus ^ 6 : ℕ)) *
        (ClosedByteMachineWork.expectedWork code publicData privateData + verificationBudget) := by
  intro ambient
  let attacker := take code publicData fuel (initialise code privateData)
  let rate := (4 : ENNReal) / (NativeFields.babyBearModulus ^ 6 : ℕ)
  let work := ClosedByteMachineWork.lifetimeWork code publicData privateData
  refine (scalar_healing_le_first_read_charge ambient params geometry dummy).trans ?_
  have charge (world : World) :
      (∑' position : ℕ, scalarHealingScore (OracleProgram.runPrefix position ambient world).run) ≤
      rate * (work world + verificationBudget) := by
    have budget := ScalarKeyBudget.bind attacker verify world _ verificationBudget
      (ScalarKeyBudget.log attacker world) (covered world)
    refine (scalarHealingScore_le_budget ambient world _ budget).trans ?_
    have attackerBound : ((run attacker world).run.2.length : ENNReal) ≤
        ClosedByteMachineWork.prefixWork code publicData privateData fuel world := by
      exact Nat.cast_le.mpr (ClosedByteMachineLogWork.log_le_work code publicData fuel (initialise code privateData) world)
    rw [Nat.cast_add]
    exact mul_le_mul' le_rfl (add_le_add (attackerBound.trans (le_iSup
      (fun fuel => ClosedByteMachineWork.prefixWork code publicData privateData fuel world) fuel)) le_rfl)
  have measured : Measurable work := ClosedByteMachineWork.lifetimeWork_measurable code publicData privateData
  have integrand : Measurable (fun world => work world + (verificationBudget : ENNReal)) :=
    measured.add measurable_const
  refine (lintegral_mono charge).trans ?_
  rw [lintegral_const_mul _ integrand,
    lintegral_add_left measured (fun _ => (verificationBudget : ENNReal)), lintegral_const]
  simp [work, rate, ClosedByteMachineWork.expectedWork]

end

/-- The registered lookup verifier charges batch index keys only to its source
opening packets. Registry setup hashes contexts without reading any streams. -/
theorem verify_batchIndexKeyBudget_min (params : Parameters) (helper : BatchParameters) (registry : Registry)
    (data : Data) (parent : Transcript) (helperFuel sourceFuel : ℕ)
    (helpers : List (NativeBabyBearSingleOpening.Responses × List NativeBabyBearColumnAuthentication.Column))
    (openings : List NativeBabyBearBatchTranscript.SourceOpening) (world : World)
    (framed : NativeTranscriptFraming.Framed parent) (prepareFits : PrepareFramesFit data registry)
    (groupFits : (NativeBabyBearLookupChild.grouped data.requests).length < TranscriptFrame.lengthLimit)
    (flatFits : (NativeBabyBearColumnAuthentication.rowCodec.encode
      ⟨NativeBabyBearLookupChild.multiplicities data.requests, data.flatFits⟩).length < TranscriptFrame.lengthLimit)
    (rootsFit : (NativeRootMessage.encode data.roots.val data.roots.property).length < TranscriptFrame.lengthLimit)
    (statementFits : ∀ state ready,
      (run (prepare params helper registry data helpers.length parent) world).run.1 = some state →
      (run (NativeBabyBearLookupPrelude.prepare params.dimension data.requests data.roots params.lookupFuel
        params.equalityFuel (NativeBabyBearLookupChild.forkedBytes data state.parent world)) world).run.1 = some ready →
      (NativeBabyBearScalarBatch.statementBytes ready.statement).length < TranscriptFrame.lengthLimit)
    (roundFits : ∀ index messages, NativeBabyBearScalarBatch.roundMessages index data.proof = some messages →
      (NativeBabyBearScalarBatch.roundBytes index messages).length < TranscriptFrame.lengthLimit)
    (terminalFits : (NativeBabyBearLookupChild.terminalBytes data.sourceValues data.helperValues).length <
      TranscriptFrame.lengthLimit)
    (openingFits : ∀ state requests finished,
      (run (prepare params helper registry data helpers.length parent) world).run.1 = some state →
      NativeBabyBearLookupChild.wireRequests data.requests = some requests →
      (run (NativeBabyBearLookupChild.program params data state.parent) world).run.1 = some finished →
      (∀ items, NativeBabyBearSingleOpening.checkedHelperItems (data.requests.val.map Request.repetitions)
        data.roots.val finished.inputs.helperClaims helpers = some items →
        ∀ item ∈ items, (NativeBabyBearSingleOpening.queryBytes item.root finished.inputs.helperQuery item.claim).length <
          TranscriptFrame.lengthLimit ∧
          (NativeBabyBearSingleOpening.responsesCodec.encode item.responses).length < TranscriptFrame.lengthLimit) ∧
      NativeBabyBearBatchTranscript.LookupClaimFramesFit finished.inputs.source.query data.sourceValues ∧
      (∀ next after,
        (run (NativeBabyBearBatchTranscript.collectSourceClaims { state with parent := next }
          (fun slot => ((registry.val[slot]?).map Source.parameters).getD helper)
          requests finished.inputs.source.query data.sourceValues) world).run.1 = some after →
        NativeBabyBearBatchTranscript.SourceFramesFit after.state openings)) :
    NativeBabyBearBatchIndexKey.KeyBudget
      (verify params helper registry data parent helperFuel sourceFuel helpers openings) world (min openings.length registry.val.length) := by
  unfold verify
  have head : NativeBabyBearBatchIndexKey.KeyBudget (prepare params helper registry data helpers.length parent) world 0 := by
    refine ⟨∅, by simp, ?_⟩
    intro input _ offset bytes _ _ observed
    exact (prepare_noOutput params helper registry data helpers.length parent world input offset bytes observed).elim
  rw [← Nat.zero_add (min openings.length registry.val.length)]
  apply NativeBabyBearBatchIndexKey.KeyBudget.bind _ _ world 0 (min openings.length registry.val.length) head
  cases prepared : (run (prepare params helper registry data helpers.length parent) world).run.1 with
  | none => exact NativeBabyBearBatchIndexKey.KeyBudget.pure none world _
  | some state =>
    have stateFramed := NativeTranscriptFraming.of_extension framed
      (prepare_extends params helper registry data helpers.length parent world state prepareFits prepared)
    have algebra := NativeBabyBearLookupChild.program_index_free params data state.parent world stateFramed
      groupFits flatFits rootsFit (fun ready => statementFits state ready prepared) roundFits terminalFits
    have budget := NativeBabyBearLookupChild.verify_batchIndexKeyBudget_min params data state helper helperFuel helpers
      (fun slot => ((registry.val[slot]?).map Source.parameters).getD helper) sourceFuel openings world
      stateFramed groupFits flatFits algebra (fun requests finished => openingFits state requests finished prepared)
    have size := (prepare_checked params helper registry data helpers.length parent world state prepared).2.2
    rw [size] at budget
    exact budget

open ClosedByteMachineBabyBearFieldWork (OpeningKeyBudget roleGeometry roleRate) in
theorem verify_openingKeyBudget (params : Parameters) (helper : BatchParameters) (registry : Registry)
    (helperRole sourceRole : NativeBrakedownCalibration.Role)
    (helperBuilt : NativeBrakedownParameters.build NativeGoldBlockCode.description helper = some (roleGeometry helperRole))
    (sourceBuilt : ∀ slot < registry.val.length,
      NativeBrakedownParameters.build NativeGoldBlockCode.description
        (((registry.val[slot]?).map Source.parameters).getD helper) = some (roleGeometry sourceRole))
    (data : Data) (parent : Transcript) (helperFuel sourceFuel : ℕ)
    (helpers : List (NativeBabyBearSingleOpening.Responses × List NativeBabyBearColumnAuthentication.Column))
    (openings : List NativeBabyBearBatchTranscript.SourceOpening) (world : World)
    (framed : NativeTranscriptFraming.Framed parent) (prepareFits : PrepareFramesFit data registry)
    (groupFits : (NativeBabyBearLookupChild.grouped data.requests).length < TranscriptFrame.lengthLimit)
    (flatFits : (NativeBabyBearColumnAuthentication.rowCodec.encode
      ⟨NativeBabyBearLookupChild.multiplicities data.requests, data.flatFits⟩).length < TranscriptFrame.lengthLimit)
    (rootsFit : (NativeRootMessage.encode data.roots.val data.roots.property).length < TranscriptFrame.lengthLimit)
    (statementFits : ∀ state ready,
      (run (prepare params helper registry data helpers.length parent) world).run.1 = some state →
      (run (NativeBabyBearLookupPrelude.prepare params.dimension data.requests data.roots params.lookupFuel
        params.equalityFuel (NativeBabyBearLookupChild.forkedBytes data state.parent world)) world).run.1 = some ready →
      (NativeBabyBearScalarBatch.statementBytes ready.statement).length < TranscriptFrame.lengthLimit)
    (roundFits : ∀ index messages, NativeBabyBearScalarBatch.roundMessages index data.proof = some messages →
      (NativeBabyBearScalarBatch.roundBytes index messages).length < TranscriptFrame.lengthLimit)
    (terminalFits : (NativeBabyBearLookupChild.terminalBytes data.sourceValues data.helperValues).length <
      TranscriptFrame.lengthLimit)
    (openingFits : ∀ state requests finished,
      (run (prepare params helper registry data helpers.length parent) world).run.1 = some state →
      NativeBabyBearLookupChild.wireRequests data.requests = some requests →
      (run (NativeBabyBearLookupChild.program params data state.parent) world).run.1 = some finished →
      (∀ items, NativeBabyBearSingleOpening.checkedHelperItems (data.requests.val.map Request.repetitions)
        data.roots.val finished.inputs.helperClaims helpers = some items →
        ∀ item ∈ items, (NativeBabyBearSingleOpening.queryBytes item.root finished.inputs.helperQuery item.claim).length <
          TranscriptFrame.lengthLimit ∧
          (NativeBabyBearSingleOpening.responsesCodec.encode item.responses).length < TranscriptFrame.lengthLimit) ∧
      NativeBabyBearBatchTranscript.LookupClaimFramesFit finished.inputs.source.query data.sourceValues ∧
      (∀ next after,
        (run (NativeBabyBearBatchTranscript.collectSourceClaims { state with parent := next }
          (fun slot => ((registry.val[slot]?).map Source.parameters).getD helper)
          requests finished.inputs.source.query data.sourceValues) world).run.1 = some after →
        NativeBabyBearBatchTranscript.SourceFramesFit after.state openings)) :
    OpeningKeyBudget parent.profile (verify params helper registry data parent helperFuel sourceFuel helpers openings) world
      (((data.requests.val.map Request.repetitions).sum : ENNReal) * roleRate helperRole +
        (((min openings.length registry.val.length : ℕ) : ENNReal) * roleRate sourceRole)) := by
  unfold verify
  let budget := ((data.requests.val.map Request.repetitions).sum : ENNReal) * roleRate helperRole +
    (((min openings.length registry.val.length : ℕ) : ENNReal) * roleRate sourceRole)
  have head : OpeningKeyBudget parent.profile (prepare params helper registry data helpers.length parent) world 0 := by
    refine ⟨∅, by simp, ?_⟩
    intro request offset bytes _ _ observed
    exact (prepare_noOutput params helper registry data helpers.length parent world request.key offset bytes observed).elim
  change OpeningKeyBudget parent.profile _ world budget
  rw [← zero_add budget]
  apply OpeningKeyBudget.bind parent.profile world _ _ 0 budget head
  cases prepared : (run (prepare params helper registry data helpers.length parent) world).run.1 with
  | none => exact OpeningKeyBudget.pure parent.profile none world _
  | some state =>
    have extended := prepare_extends params helper registry data helpers.length parent world state prepareFits prepared
    have stateFramed := NativeTranscriptFraming.of_extension framed extended
    have algebra := NativeBabyBearLookupChild.program_openingKeyBudget state.parent.profile params data state.parent
      world stateFramed groupFits flatFits rootsFit (fun ready => statementFits state ready prepared) roundFits terminalFits
    have size := (prepare_checked params helper registry data helpers.length parent world state prepared).2.2
    have covered := NativeBabyBearLookupChild.verify_openingKeyBudget params data state helper helperFuel helpers
      (fun slot => ((registry.val[slot]?).map Source.parameters).getD helper) sourceFuel openings world
      stateFramed groupFits flatFits helperRole sourceRole helperBuilt
      (fun slot inside => sourceBuilt slot (by simpa only [size] using inside))
      algebra (fun requests finished => openingFits state requests finished prepared)
    obtain ⟨_, _, _, profileEq⟩ := extended
    rwa [profileEq, size] at covered

theorem verify_batchIndexKeyBudget (params : Parameters) (helper : BatchParameters) (registry : Registry)
    (data : Data) (parent : Transcript) (helperFuel sourceFuel : ℕ)
    (helpers : List (NativeBabyBearSingleOpening.Responses × List NativeBabyBearColumnAuthentication.Column))
    (openings : List NativeBabyBearBatchTranscript.SourceOpening) (world : World)
    (framed : NativeTranscriptFraming.Framed parent) (prepareFits : PrepareFramesFit data registry)
    (groupFits : (NativeBabyBearLookupChild.grouped data.requests).length < TranscriptFrame.lengthLimit)
    (flatFits : (NativeBabyBearColumnAuthentication.rowCodec.encode
      ⟨NativeBabyBearLookupChild.multiplicities data.requests, data.flatFits⟩).length < TranscriptFrame.lengthLimit)
    (rootsFit : (NativeRootMessage.encode data.roots.val data.roots.property).length < TranscriptFrame.lengthLimit)
    (statementFits : ∀ state ready,
      (run (prepare params helper registry data helpers.length parent) world).run.1 = some state →
      (run (NativeBabyBearLookupPrelude.prepare params.dimension data.requests data.roots params.lookupFuel
        params.equalityFuel (NativeBabyBearLookupChild.forkedBytes data state.parent world)) world).run.1 = some ready →
      (NativeBabyBearScalarBatch.statementBytes ready.statement).length < TranscriptFrame.lengthLimit)
    (roundFits : ∀ index messages, NativeBabyBearScalarBatch.roundMessages index data.proof = some messages →
      (NativeBabyBearScalarBatch.roundBytes index messages).length < TranscriptFrame.lengthLimit)
    (terminalFits : (NativeBabyBearLookupChild.terminalBytes data.sourceValues data.helperValues).length <
      TranscriptFrame.lengthLimit)
    (openingFits : ∀ state requests finished,
      (run (prepare params helper registry data helpers.length parent) world).run.1 = some state →
      NativeBabyBearLookupChild.wireRequests data.requests = some requests →
      (run (NativeBabyBearLookupChild.program params data state.parent) world).run.1 = some finished →
      (∀ items, NativeBabyBearSingleOpening.checkedHelperItems (data.requests.val.map Request.repetitions)
        data.roots.val finished.inputs.helperClaims helpers = some items →
        ∀ item ∈ items, (NativeBabyBearSingleOpening.queryBytes item.root finished.inputs.helperQuery item.claim).length <
          TranscriptFrame.lengthLimit ∧
          (NativeBabyBearSingleOpening.responsesCodec.encode item.responses).length < TranscriptFrame.lengthLimit) ∧
      NativeBabyBearBatchTranscript.LookupClaimFramesFit finished.inputs.source.query data.sourceValues ∧
      (∀ next after,
        (run (NativeBabyBearBatchTranscript.collectSourceClaims { state with parent := next }
          (fun slot => ((registry.val[slot]?).map Source.parameters).getD helper)
          requests finished.inputs.source.query data.sourceValues) world).run.1 = some after →
        NativeBabyBearBatchTranscript.SourceFramesFit after.state openings)) :
    NativeBabyBearBatchIndexKey.KeyBudget
      (verify params helper registry data parent helperFuel sourceFuel helpers openings) world openings.length := by
  obtain ⟨keys, size, covered⟩ := verify_batchIndexKeyBudget_min params helper registry data parent helperFuel sourceFuel
    helpers openings world framed prepareFits groupFits flatFits rootsFit statementFits roundFits terminalFits openingFits
  exact ⟨keys, size.trans (Nat.min_le_left _ _), covered⟩


theorem acceptedVerify_fieldBeforeIndex (params : Parameters) (helper : BatchParameters) (registry : Registry)
    (data : Data) (parent : Transcript) (helperFuel sourceFuel : ℕ)
    (helpers : List (NativeBabyBearSingleOpening.Responses × List NativeBabyBearColumnAuthentication.Column))
    (openings : List NativeBabyBearBatchTranscript.SourceOpening) (world : World)
    (framed : NativeTranscriptFraming.Framed parent) (prepareFits : PrepareFramesFit data registry)
    (groupFits : (NativeBabyBearLookupChild.grouped data.requests).length < TranscriptFrame.lengthLimit)
    (flatFits : (NativeBabyBearColumnAuthentication.rowCodec.encode
      ⟨NativeBabyBearLookupChild.multiplicities data.requests, data.flatFits⟩).length < TranscriptFrame.lengthLimit)
    (rootsFit : (NativeRootMessage.encode data.roots.val data.roots.property).length < TranscriptFrame.lengthLimit)
    (statementFits : ∀ state ready,
      (run (prepare params helper registry data helpers.length parent) world).run.1 = some state →
      (run (NativeBabyBearLookupPrelude.prepare params.dimension data.requests data.roots params.lookupFuel
        params.equalityFuel (NativeBabyBearLookupChild.forkedBytes data state.parent world)) world).run.1 = some ready →
      (NativeBabyBearScalarBatch.statementBytes ready.statement).length < TranscriptFrame.lengthLimit)
    (roundFits : ∀ index messages, NativeBabyBearScalarBatch.roundMessages index data.proof = some messages →
      (NativeBabyBearScalarBatch.roundBytes index messages).length < TranscriptFrame.lengthLimit)
    (terminalFits : (NativeBabyBearLookupChild.terminalBytes data.sourceValues data.helperValues).length <
      TranscriptFrame.lengthLimit)
    (openingFits : ∀ state requests finished,
      (run (prepare params helper registry data helpers.length parent) world).run.1 = some state →
      NativeBabyBearLookupChild.wireRequests data.requests = some requests →
      (run (NativeBabyBearLookupChild.program params data state.parent) world).run.1 = some finished →
      (∀ items, NativeBabyBearSingleOpening.checkedHelperItems (data.requests.val.map Request.repetitions)
        data.roots.val finished.inputs.helperClaims helpers = some items →
        ∀ item ∈ items, (NativeBabyBearSingleOpening.queryBytes item.root finished.inputs.helperQuery item.claim).length <
          TranscriptFrame.lengthLimit ∧
          (NativeBabyBearSingleOpening.responsesCodec.encode item.responses).length < TranscriptFrame.lengthLimit) ∧
      NativeBabyBearBatchTranscript.LookupClaimFramesFit finished.inputs.source.query data.sourceValues ∧
      (∀ next after,
        (run (NativeBabyBearBatchTranscript.collectSourceClaims { state with parent := next }
          (fun slot => ((registry.val[slot]?).map Source.parameters).getD helper)
          requests finished.inputs.source.query data.sourceValues) world).run.1 = some after →
        NativeBabyBearBatchTranscript.SourceFramesFit after.state openings))
    (terminal : Transcript)
    (accepted : (run (verify params helper registry data parent helperFuel sourceFuel helpers openings) world).run.1 =
      some terminal) :
    NativeBabyBearBatchIndexKey.FieldBeforeIndex
      (run (verify params helper registry data parent helperFuel sourceFuel helpers openings) world).run.2 := by
  unfold verify at accepted ⊢
  apply NativeBabyBearBatchIndexKey.fieldBeforeIndex_bind _ _ world
  · exact NativeBabyBearBatchIndexKey.FieldBeforeIndex.of_noIndex _
      (fun input offset bytes _ _ _ => prepare_noOutput params helper registry data helpers.length
        parent world input offset bytes)
  · rw [OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
    cases prepared : (run (prepare params helper registry data helpers.length parent) world).run.1 with
    | none => rw [prepared] at accepted; contradiction
    | some state =>
      rw [prepared, Option.elim_some] at accepted
      have stateFramed := NativeTranscriptFraming.of_extension framed
        (prepare_extends params helper registry data helpers.length parent world state prepareFits prepared)
      have algebra := NativeBabyBearLookupChild.program_index_free params data state.parent world stateFramed
        groupFits flatFits rootsFit (fun ready => statementFits state ready prepared) roundFits terminalFits
      exact NativeBabyBearLookupChild.acceptedVerify_fieldBeforeIndex params data state helper helperFuel helpers
        (fun slot => ((registry.val[slot]?).map Source.parameters).getD helper) sourceFuel openings world
        stateFramed groupFits flatFits algebra (fun requests finished => openingFits state requests finished prepared)
        terminal accepted


open NativeBabyBearSingleIndexCut (ColumnKeyBudget) in
/-- Only helper calls contribute single-opening column keys. The
original repetition count bounds them even in a rejecting run. -/
theorem verify_columnKeyBudget (params : Parameters) (helper : BatchParameters) (registry : Registry)
    (data : Data) (parent : Transcript) (helperFuel sourceFuel : ℕ)
    (helpers : List (NativeBabyBearSingleOpening.Responses × List NativeBabyBearColumnAuthentication.Column))
    (openings : List NativeBabyBearBatchTranscript.SourceOpening) (world : World)
    (framed : NativeTranscriptFraming.Framed parent) (prepareFits : PrepareFramesFit data registry)
    (groupFits : (NativeBabyBearLookupChild.grouped data.requests).length < TranscriptFrame.lengthLimit)
    (flatFits : (NativeBabyBearColumnAuthentication.rowCodec.encode
      ⟨NativeBabyBearLookupChild.multiplicities data.requests, data.flatFits⟩).length < TranscriptFrame.lengthLimit)
    (rootsFit : (NativeRootMessage.encode data.roots.val data.roots.property).length < TranscriptFrame.lengthLimit)
    (statementFits : ∀ state ready,
      (run (prepare params helper registry data helpers.length parent) world).run.1 = some state →
      (run (NativeBabyBearLookupPrelude.prepare params.dimension data.requests data.roots params.lookupFuel
        params.equalityFuel (NativeBabyBearLookupChild.forkedBytes data state.parent world)) world).run.1 = some ready →
      (NativeBabyBearScalarBatch.statementBytes ready.statement).length < TranscriptFrame.lengthLimit)
    (roundFits : ∀ index messages, NativeBabyBearScalarBatch.roundMessages index data.proof = some messages →
      (NativeBabyBearScalarBatch.roundBytes index messages).length < TranscriptFrame.lengthLimit)
    (terminalFits : (NativeBabyBearLookupChild.terminalBytes data.sourceValues data.helperValues).length <
      TranscriptFrame.lengthLimit)
    (openingFits : ∀ state requests finished,
      (run (prepare params helper registry data helpers.length parent) world).run.1 = some state →
      NativeBabyBearLookupChild.wireRequests data.requests = some requests →
      (run (NativeBabyBearLookupChild.program params data state.parent) world).run.1 = some finished →
      (∀ items, NativeBabyBearSingleOpening.checkedHelperItems (data.requests.val.map Request.repetitions)
        data.roots.val finished.inputs.helperClaims helpers = some items →
        ∀ item ∈ items, (NativeBabyBearSingleOpening.queryBytes item.root finished.inputs.helperQuery item.claim).length <
          TranscriptFrame.lengthLimit ∧
          (NativeBabyBearSingleOpening.responsesCodec.encode item.responses).length < TranscriptFrame.lengthLimit) ∧
      NativeBabyBearBatchTranscript.LookupClaimFramesFit finished.inputs.source.query data.sourceValues ∧
      (∀ next after,
        (run (NativeBabyBearBatchTranscript.collectSourceClaims { state with parent := next }
          (fun slot => ((registry.val[slot]?).map Source.parameters).getD helper)
          requests finished.inputs.source.query data.sourceValues) world).run.1 = some after →
        NativeBabyBearBatchTranscript.SourceFramesFit after.state openings)) :
    ColumnKeyBudget (verify params helper registry data parent helperFuel sourceFuel helpers openings) world
      (data.requests.val.map Request.repetitions).sum := by
  let budget := (data.requests.val.map Request.repetitions).sum
  unfold verify
  change ColumnKeyBudget _ world budget
  rw [← Nat.zero_add budget]
  apply ColumnKeyBudget.bind _ _ world 0 budget
    (prepare_columnKeyBudget params helper registry data helpers.length parent world)
  cases prepared : (run (prepare params helper registry data helpers.length parent) world).run.1 with
  | none => exact ColumnKeyBudget.pure none world _
  | some state =>
    have pre := prepare_extends params helper registry data helpers.length parent world state prepareFits prepared
    have stateFramed := NativeTranscriptFraming.of_extension framed pre
    dsimp only [Option.elim_some]
    unfold NativeBabyBearLookupChild.verify
    cases wired : NativeBabyBearLookupChild.wireRequests data.requests with
    | none => exact ColumnKeyBudget.pure none world _
    | some requests =>
      obtain ⟨keys, size, covered⟩ := NativeBabyBearLookupChild.program_index_free params data state.parent
        world stateFramed groupFits flatFits rootsFit (fun ready => statementFits state ready prepared) roundFits terminalFits
      have algebra : ColumnKeyBudget (NativeBabyBearLookupChild.program params data state.parent) world 0 := by
        refine ⟨keys, size, ?_⟩
        intro input quote offset bytes parsed _ observed
        obtain ⟨index, indexParsed, _⟩ := Option.bind_eq_some_iff.mp parsed
        exact covered input offset bytes (by simp [indexParsed]) observed
      change ColumnKeyBudget (bind (NativeBabyBearLookupChild.program params data state.parent) _) world budget
      rw [← Nat.zero_add budget]
      apply ColumnKeyBudget.bind _ _ world 0 budget algebra
      cases executed : (run (NativeBabyBearLookupChild.program params data state.parent) world).run.1 with
      | none => exact ColumnKeyBudget.pure none world _
      | some finished =>
        obtain ⟨helperFits, sourceFits, batchFits⟩ := openingFits state requests finished prepared wired executed
        have child := NativeBabyBearLookupChild.program_extends params data state.parent world finished groupFits flatFits executed
        exact NativeBabyBearBatchTranscript.sharedLookupOpenings_columnKeyBudget helper helperFuel
          finished.inputs.helperQuery (data.requests.val.map Request.repetitions) data.roots.val
          finished.inputs.helperClaims helpers helperFits { state with parent := finished.parent }
          (fun slot => ((registry.val[slot]?).map Source.parameters).getD helper) sourceFuel
          requests finished.inputs.source.query data.sourceValues openings sourceFits
          (NativeTranscriptFraming.of_extension stateFramed child) world batchFits

open NativeBabyBearSingleIndexCut (FieldBeforeIndex fieldBeforeIndex_of_zero_column_budget) in
/-- On accepted registered runs, the helper loop supplies single-opening
order and the other phases issue no decodable single-opening indices. -/
theorem acceptedVerify_singleFieldBeforeIndex_of_build (params : Parameters) (helper : BatchParameters) (registry : Registry)
    (data : Data) (parent : Transcript) (helperFuel sourceFuel : ℕ)
    (helpers : List (NativeBabyBearSingleOpening.Responses × List NativeBabyBearColumnAuthentication.Column))
    (openings : List NativeBabyBearBatchTranscript.SourceOpening) (world : World)
    (framed : NativeTranscriptFraming.Framed parent) (prepareFits : PrepareFramesFit data registry)
    (groupFits : (NativeBabyBearLookupChild.grouped data.requests).length < TranscriptFrame.lengthLimit)
    (flatFits : (NativeBabyBearColumnAuthentication.rowCodec.encode
      ⟨NativeBabyBearLookupChild.multiplicities data.requests, data.flatFits⟩).length < TranscriptFrame.lengthLimit)
    (rootsFit : (NativeRootMessage.encode data.roots.val data.roots.property).length < TranscriptFrame.lengthLimit)
    (statementFits : ∀ state ready,
      (run (prepare params helper registry data helpers.length parent) world).run.1 = some state →
      (run (NativeBabyBearLookupPrelude.prepare params.dimension data.requests data.roots params.lookupFuel
        params.equalityFuel (NativeBabyBearLookupChild.forkedBytes data state.parent world)) world).run.1 = some ready →
      (NativeBabyBearScalarBatch.statementBytes ready.statement).length < TranscriptFrame.lengthLimit)
    (roundFits : ∀ index messages, NativeBabyBearScalarBatch.roundMessages index data.proof = some messages →
      (NativeBabyBearScalarBatch.roundBytes index messages).length < TranscriptFrame.lengthLimit)
    (terminalFits : (NativeBabyBearLookupChild.terminalBytes data.sourceValues data.helperValues).length <
      TranscriptFrame.lengthLimit)
    (openingFits : ∀ state requests finished,
      (run (prepare params helper registry data helpers.length parent) world).run.1 = some state →
      NativeBabyBearLookupChild.wireRequests data.requests = some requests →
      (run (NativeBabyBearLookupChild.program params data state.parent) world).run.1 = some finished →
      (∀ items, NativeBabyBearSingleOpening.checkedHelperItems (data.requests.val.map Request.repetitions)
        data.roots.val finished.inputs.helperClaims helpers = some items →
        ∀ item ∈ items, (NativeBabyBearSingleOpening.queryBytes item.root finished.inputs.helperQuery item.claim).length <
          TranscriptFrame.lengthLimit ∧
          (NativeBabyBearSingleOpening.responsesCodec.encode item.responses).length < TranscriptFrame.lengthLimit) ∧
      NativeBabyBearBatchTranscript.LookupClaimFramesFit finished.inputs.source.query data.sourceValues ∧
      (∀ next after,
        (run (NativeBabyBearBatchTranscript.collectSourceClaims { state with parent := next }
          (fun slot => ((registry.val[slot]?).map Source.parameters).getD helper)
          requests finished.inputs.source.query data.sourceValues) world).run.1 = some after →
        NativeBabyBearBatchTranscript.SourceFramesFit after.state openings))
    (role : NativeBrakedownCalibration.Role)
    (built : NativeBrakedownParameters.build NativeGoldBlockCode.description helper =
      some (ClosedByteMachineBabyBearFieldWork.roleGeometry role))
    (width : helper.width.val = NativeBrakedownCalibration.testWidth .babyBear role)
    (terminal : Transcript)
    (accepted : (run (verify params helper registry data parent helperFuel sourceFuel helpers openings) world).run.1 =
      some terminal) :
    FieldBeforeIndex parent.profile
      (run (verify params helper registry data parent helperFuel sourceFuel helpers openings) world).run.2 := by
  unfold verify at accepted ⊢
  rw [OracleProgram.run_bind, ObservationReplay.run_bind] at accepted ⊢
  cases prepared : (run (prepare params helper registry data helpers.length parent) world).run.1 with
  | none => simp [prepared, run] at accepted
  | some state =>
    simp only [prepared, Option.elim_some] at accepted ⊢
    unfold NativeBabyBearLookupChild.verify at accepted ⊢
    cases wired : NativeBabyBearLookupChild.wireRequests data.requests with
    | none => simp [wired, run] at accepted
    | some requests =>
      simp only [wired, OracleProgram.run_bind, ObservationReplay.run_bind] at accepted ⊢
      cases executed : (run (NativeBabyBearLookupChild.program params data state.parent) world).run.1 with
      | none => simp [executed, run] at accepted
      | some finished =>
        simp only [executed, Option.elim_some, NativeBabyBearBatchTranscript.verifySharedLookupOpenings,
          OracleProgram.run_bind, ObservationReplay.run_bind] at accepted ⊢
        let helperProgram := NativeBabyBearSingleOpening.verifySharedHelpers helper helperFuel
          finished.inputs.helperQuery (data.requests.val.map Request.repetitions) data.roots.val
          finished.inputs.helperClaims helpers finished.parent
        cases opened : (run helperProgram world).run.1 with
        | none =>
          change (run ((run helperProgram world).run.1.elim (.pure none) _) world).run.1 = some terminal at accepted
          rw [opened] at accepted
          contradiction
        | some afterHelpers =>
          have pre := prepare_extends params helper registry data helpers.length parent world state prepareFits prepared
          have child := NativeBabyBearLookupChild.program_extends params data state.parent world finished groupFits flatFits executed
          have stateFramed := NativeTranscriptFraming.of_extension framed pre
          have finishedFramed := NativeTranscriptFraming.of_extension stateFramed child
          obtain ⟨helperFits, sourceFits, batchFits⟩ := openingFits state requests finished prepared wired executed
          have helperExt := NativeBabyBearSingleOpening.verifySharedHelpers_extends helper helperFuel
            finished.inputs.helperQuery (data.requests.val.map Request.repetitions) data.roots.val
            finished.inputs.helperClaims helpers finished.parent world afterHelpers helperFits opened
          have helperOrdered := NativeBabyBearSingleIndexCut.accepted_sharedHelpers_fieldBeforeIndex_of_build helper role
            helperFuel finished.inputs.helperQuery (data.requests.val.map Request.repetitions) data.roots.val
            finished.inputs.helperClaims helpers finished.parent afterHelpers world built width finishedFramed helperFits opened
          obtain ⟨_, _, _, profileEq⟩ := pre.trans child
          rw [profileEq] at helperOrdered
          have preOrdered := FieldBeforeIndex.of_noIndex parent.profile _
            (fun input offset bytes _ _ _ => prepare_noOutput params helper registry data helpers.length parent world input offset bytes)
          obtain ⟨keys, size, covered⟩ := NativeBabyBearLookupChild.program_index_free params data state.parent
            world stateFramed groupFits flatFits rootsFit (fun ready => statementFits state ready prepared) roundFits terminalFits
          have childBudget : NativeBabyBearSingleIndexCut.ColumnKeyBudget
              (NativeBabyBearLookupChild.program params data state.parent) world 0 := by
            refine ⟨keys, size, ?_⟩
            intro input quote offset bytes parsed _ observed
            obtain ⟨index, indexParsed, _⟩ := Option.bind_eq_some_iff.mp parsed
            exact covered input offset bytes (by simp [indexParsed]) observed
          have childOrdered := fieldBeforeIndex_of_zero_column_budget parent.profile _ world childBudget
          have sourceBudget := NativeBabyBearBatchTranscript.lookupSources_columnKeyBudget
            { state with parent := afterHelpers } (fun slot => ((registry.val[slot]?).map Source.parameters).getD helper)
            sourceFuel requests finished.inputs.source.query data.sourceValues openings sourceFits
            (NativeTranscriptFraming.of_extension finishedFramed helperExt) world (batchFits afterHelpers)
          have sourceOrdered := fieldBeforeIndex_of_zero_column_budget parent.profile _ world sourceBudget
          exact preOrdered.append (childOrdered.append (helperOrdered.append sourceOrdered))

open NativeBabyBearSingleIndexCut (FieldBeforeIndex fieldBeforeIndex_of_zero_column_budget) in
-- Preserve the named quota argument of the calibrated interface.
set_option linter.unusedVariables false in
theorem acceptedVerify_singleFieldBeforeIndex (params : Parameters) (helper : BatchParameters) (registry : Registry)
    (data : Data) (parent : Transcript) (helperFuel sourceFuel : ℕ)
    (helpers : List (NativeBabyBearSingleOpening.Responses × List NativeBabyBearColumnAuthentication.Column))
    (openings : List NativeBabyBearBatchTranscript.SourceOpening) (world : World)
    (framed : NativeTranscriptFraming.Framed parent) (prepareFits : PrepareFramesFit data registry)
    (groupFits : (NativeBabyBearLookupChild.grouped data.requests).length < TranscriptFrame.lengthLimit)
    (flatFits : (NativeBabyBearColumnAuthentication.rowCodec.encode
      ⟨NativeBabyBearLookupChild.multiplicities data.requests, data.flatFits⟩).length < TranscriptFrame.lengthLimit)
    (rootsFit : (NativeRootMessage.encode data.roots.val data.roots.property).length < TranscriptFrame.lengthLimit)
    (statementFits : ∀ state ready,
      (run (prepare params helper registry data helpers.length parent) world).run.1 = some state →
      (run (NativeBabyBearLookupPrelude.prepare params.dimension data.requests data.roots params.lookupFuel
        params.equalityFuel (NativeBabyBearLookupChild.forkedBytes data state.parent world)) world).run.1 = some ready →
      (NativeBabyBearScalarBatch.statementBytes ready.statement).length < TranscriptFrame.lengthLimit)
    (roundFits : ∀ index messages, NativeBabyBearScalarBatch.roundMessages index data.proof = some messages →
      (NativeBabyBearScalarBatch.roundBytes index messages).length < TranscriptFrame.lengthLimit)
    (terminalFits : (NativeBabyBearLookupChild.terminalBytes data.sourceValues data.helperValues).length <
      TranscriptFrame.lengthLimit)
    (openingFits : ∀ state requests finished,
      (run (prepare params helper registry data helpers.length parent) world).run.1 = some state →
      NativeBabyBearLookupChild.wireRequests data.requests = some requests →
      (run (NativeBabyBearLookupChild.program params data state.parent) world).run.1 = some finished →
      (∀ items, NativeBabyBearSingleOpening.checkedHelperItems (data.requests.val.map Request.repetitions)
        data.roots.val finished.inputs.helperClaims helpers = some items →
        ∀ item ∈ items, (NativeBabyBearSingleOpening.queryBytes item.root finished.inputs.helperQuery item.claim).length <
          TranscriptFrame.lengthLimit ∧
          (NativeBabyBearSingleOpening.responsesCodec.encode item.responses).length < TranscriptFrame.lengthLimit) ∧
      NativeBabyBearBatchTranscript.LookupClaimFramesFit finished.inputs.source.query data.sourceValues ∧
      (∀ next after,
        (run (NativeBabyBearBatchTranscript.collectSourceClaims { state with parent := next }
          (fun slot => ((registry.val[slot]?).map Source.parameters).getD helper)
          requests finished.inputs.source.query data.sourceValues) world).run.1 = some after →
        NativeBabyBearBatchTranscript.SourceFramesFit after.state openings))
    (role : NativeBrakedownCalibration.Role)
    (built : NativeBrakedownParameters.build NativeGoldBlockCode.description helper =
      some (ClosedByteMachineBabyBearFieldWork.roleGeometry role))
    (width : helper.width.val = NativeBrakedownCalibration.testWidth .babyBear role)
    (quota : 544 ≤ helper.queries.val)
    (terminal : Transcript)
    (accepted : (run (verify params helper registry data parent helperFuel sourceFuel helpers openings) world).run.1 =
      some terminal) :
    FieldBeforeIndex parent.profile
      (run (verify params helper registry data parent helperFuel sourceFuel helpers openings) world).run.2 :=
  acceptedVerify_singleFieldBeforeIndex_of_build params helper registry data parent helperFuel sourceFuel
    helpers openings world framed prepareFits groupFits flatFits rootsFit statementFits roundFits terminalFits
    openingFits role built width terminal accepted

open NativeBrakedownCalibration (left roleVariables)
open NativeBabyBearLookupTerminal (sourceReferenceLog registrySourceValue terminalValue SourceBatchCalibration)
open ClosedByteMachineBabyBearFieldWork (event fromRequest verifierCandidateUsing decodeOpeningFieldRequest)

/-- Source failure events share the profile of the registered verifier. -/
def SourceOpeningFailure {A : Type} (program : Program A) (world : World) (profile dummy : Digest)
    (role : NativeBrakedownCalibration.Role) : Prop :=
  (∃ input quote, ∃ first : ProgramFirstStreamRead.First program world input,
    NativeBabyBearBatchIndexKey.parse input = some quote ∧
    CausalStreamExposure.seen (OracleProgram.runPrefix first.position program world).run.2 quote.fieldKey = false ∧
    NativeBabyBearBatchRoot.receiptQuoteEvent
      (NativeBabyBearBatchRoot.selectAnyReceiptQuote OracleProgramMachine.step profile)
      (OracleProgram.runPrefix first.position program world).run world) ∨
  (∃ position, event dummy OracleProgramMachine.step
    (fromRequest dummy (verifierCandidateUsing (decodeOpeningFieldRequest profile)))
    (OracleProgram.runPrefix position program world).run world) ∨
  (∃ position, NativeBabyBearBatchIndexKey.sparseEventAt program profile dummy role position world)

/-- A bad source equation in the actual scalar terminal, indexed by the
executed job and its advertised helper value. -/
def TerminalSourceMismatch {A : Type} (program : Program A) (world : World)
    (params : Parameters) (helper : BatchParameters) (registry : Registry)
    (data : Data) (parent : Transcript) (helperOpenings : ℕ)
    (role : NativeBrakedownCalibration.Role) (sourceRole : role = .source ∨ role = .finalSource)
    (dummy : Digest) : Prop :=
  ∃ point : Fin (3 + (left .babyBear role + (roleVariables .babyBear role - left .babyBear role))) →
      NativeExtensionFields.BabyBear6,
    ∃ state ready terminal,
        (run (prepare params helper registry data helperOpenings parent) world).run.1 = some state ∧
        (run (NativeBabyBearLookupPrelude.prepare params.dimension data.requests data.roots params.lookupFuel
          params.equalityFuel (NativeBabyBearLookupChild.forkedBytes data state.parent world)) world).run.1 = some ready ∧
        (run (NativeBabyBearScalarBatch.verify ready.statement data.proof params.scalarFuel ready.transcript) world).run.1 =
          some terminal ∧
        terminal.point = List.ofFn point ∧
        ∃ index job helperValue identity,
          ready.jobs[index]? = some job ∧
          (data.helperValues.val.map NativeFieldWire.babyExtensionValue)[index]? = some helperValue ∧
          terminal.expected[2 * index + 1]? = some identity ∧
          terminalValue (List.ofFn point) job (job.sourceSlots.map
            (registrySourceValue role sourceRole dummy (sourceReferenceLog program world dummy) point state))
            helperValue ≠ some identity

section

local instance : DecidableEq Digest := NativeGoldColumnAuthentication.digestDecidableEq

/-- A discrepancy at an indexed job of the actual accepted scalar terminal
enters the source-opening failure events under safe root history. -/
theorem acceptedVerify_source_failure {A : Type} (program : Program A)
    (params : Parameters) (helper : BatchParameters) (registry : Registry)
    (role : NativeBrakedownCalibration.Role) (sourceRole : role = .source ∨ role = .finalSource)
    (dummy : Digest) (data : Data) (parent : Transcript) (helperFuel sourceFuel : ℕ)
    (helpers : List (NativeBabyBearSingleOpening.Responses × List NativeBabyBearColumnAuthentication.Column))
    (openings : List NativeBabyBearBatchTranscript.SourceOpening) (world : World)
    (framed : NativeTranscriptFraming.Framed parent) (prepareFits : PrepareFramesFit data registry)
    (groupFits : (NativeBabyBearLookupChild.grouped data.requests).length < TranscriptFrame.lengthLimit)
    (flatFits : (NativeBabyBearColumnAuthentication.rowCodec.encode
      ⟨NativeBabyBearLookupChild.multiplicities data.requests, data.flatFits⟩).length < TranscriptFrame.lengthLimit)
    (openingFits : ∀ state requests finished,
      (run (prepare params helper registry data helpers.length parent) world).run.1 = some state →
      NativeBabyBearLookupChild.wireRequests data.requests = some requests →
      (run (NativeBabyBearLookupChild.program params data state.parent) world).run.1 = some finished →
      (∀ items, NativeBabyBearSingleOpening.checkedHelperItems (data.requests.val.map Request.repetitions)
        data.roots.val finished.inputs.helperClaims helpers = some items →
        ∀ item ∈ items, (NativeBabyBearSingleOpening.queryBytes item.root finished.inputs.helperQuery item.claim).length <
          TranscriptFrame.lengthLimit ∧
          (NativeBabyBearSingleOpening.responsesCodec.encode item.responses).length < TranscriptFrame.lengthLimit) ∧
      NativeBabyBearBatchTranscript.LookupClaimFramesFit finished.inputs.source.query data.sourceValues ∧
      (∀ next after,
        (run (NativeBabyBearBatchTranscript.collectSourceClaims { state with parent := next }
          (fun slot => ((registry.val[slot]?).map Source.parameters).getD helper)
          requests finished.inputs.source.query data.sourceValues) world).run.1 = some after →
        NativeBabyBearBatchTranscript.SourceFramesFit after.state openings))
    (next : Transcript)
    (accepted : (run (verify params helper registry data parent helperFuel sourceFuel helpers openings) world).run.1 = some next)
    (included : (run (verify params helper registry data parent helperFuel sourceFuel helpers openings) world).run.2.Sublist
      (run program world).run.2)
    (padding : params.sourcePadding = 2)
    (dimensions : params.sourceVariables = left .babyBear role + (roleVariables .babyBear role - left .babyBear role))
    (calibrated : ∀ slot < registry.val.length,
      SourceBatchCalibration role (((registry.val[slot]?).map Source.parameters).getD helper))
    (mismatch : TerminalSourceMismatch program world params helper registry data parent helpers.length role sourceRole dummy)
    (safe : CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2) :
    SourceOpeningFailure program world parent.profile dummy role := by
  cases params with
  | mk dimension helperPadding sourcePadding sourceVariables helperFits sourceFits lookupFuel equalityFuel scalarFuel =>
    dsimp only at padding dimensions
    subst sourcePadding
    subst sourceVariables
    let params : Parameters := ⟨dimension, helperPadding, 2, left .babyBear role + (roleVariables .babyBear role - left .babyBear role), helperFits, sourceFits, lookupFuel, equalityFuel, scalarFuel⟩
    let parameters := fun (slot : ℕ) => ((registry.val[slot]?).map Source.parameters).getD helper
    obtain ⟨state, requests, finished, afterHelpers, prepared, wired, executed, helpersOpened, opened, sourceLog, _, _⟩ :=
      acceptedVerify_sourceRun params helper registry data parent helperFuel sourceFuel helpers openings world next accepted
    obtain ⟨ready, terminal, sampled, scalar, guarded, _, _⟩ :=
      NativeBabyBearLookupChild.program_terminal_origin params data state.parent world finished executed
    obtain ⟨point, foundState, foundReady, foundTerminal, prepared', sampled', scalar',
      pointEq, index, job, helperValue, identity, atJob, atHelper, atIdentity, wrong⟩ := mismatch
    have stateEq := Option.some.inj (prepared'.symm.trans prepared)
    subst foundState
    have readyEq := Option.some.inj (sampled'.symm.trans sampled)
    subst foundReady
    have terminalEq := Option.some.inj (scalar'.symm.trans scalar)
    subst foundTerminal
    have member := List.mem_of_getElem? atJob
    obtain ⟨request, registered, _, slots⟩ :=
      NativeBabyBearLookupChild.prepared_job_wire_request params.dimension data.requests data.roots params.lookupFuel
        params.equalityFuel (NativeBabyBearLookupChild.forkedBytes data state.parent world) world ready sampled
        requests wired job member
    have projected := NativeBabyBearLookupTerminal.guardOpeningInputs_sourceProjection _ _ _ _ _
      ready.jobs data.helperValues.val data.sourceValues.val terminal finished.inputs guarded
    have checked := (NativeBabyBearLookupTerminal.guardOpeningInputs_checked _ _ _ _ _ ready.jobs
      data.helperValues.val data.sourceValues.val terminal finished.inputs guarded).1
    have sumInside : 2 * index < terminal.expected.length := by
      have inside := (List.getElem?_eq_some_iff.mp atIdentity).1
      omega
    let sum := terminal.expected[2 * index]
    have atSum : terminal.expected[2 * index]? = some sum := List.getElem?_eq_getElem sumInside
    have jobChecked := NativeBabyBearLookupTerminal.checkJobs_at _ _ _ _ _ _ _ checked index job
      helperValue sum identity atJob atHelper atSum atIdentity
    rw [pointEq] at projected jobChecked
    obtain ⟨helpersFit, claimsFit, batchesFit⟩ := openingFits state requests finished prepared wired executed
    have preload := prepare_extends params helper registry data helpers.length parent world state prepareFits prepared
    have child := NativeBabyBearLookupChild.program_extends params data state.parent world finished groupFits flatFits executed
    have helperExtension := NativeBabyBearSingleOpening.verifySharedHelpers_extends helper helperFuel
      finished.inputs.helperQuery (data.requests.val.map Request.repetitions) data.roots.val
      finished.inputs.helperClaims helpers finished.parent world afterHelpers helpersFit helpersOpened
    let sourceState := { state with parent := afterHelpers }
    have ancestry : NativeTranscriptExtension.Extends parent sourceState.parent := preload.trans (child.trans helperExtension)
    have sourceFramed := NativeTranscriptFraming.of_extension framed ancestry
    have coherent : NativeBabyBearBatchTranscript.SourceContextCoherent parameters world sourceState :=
      prepare_sourceContextCoherent params helper registry data helpers.length parent world state prepared
    have size := (prepare_checked params helper registry data helpers.length parent world state prepared).2.2
    have sourceCalibrated : ∀ slot < sourceState.sources.val.length, SourceBatchCalibration role (parameters slot) :=
      fun slot inside => calibrated slot (by simpa only [sourceState, size] using inside)
    let collect := NativeBabyBearBatchTranscript.collectSourceClaims sourceState parameters requests
      finished.inputs.source.query data.sourceValues
    cases collected : (run collect world).run.1 with
    | none =>
      change (run (NativeBabyBearBatchTranscript.verifyLookupSources sourceState parameters sourceFuel requests
        finished.inputs.source.query data.sourceValues openings) world).run.1 = some next at opened
      unfold NativeBabyBearBatchTranscript.verifyLookupSources at opened
      rw [OracleProgram.run_bind, ObservationReplay.run_bind] at opened
      change (run ((run collect world).run.1.elim (.pure none) _) world).run.1 = some next at opened
      rw [collected] at opened
      contradiction
    | some after =>
      obtain ⟨call, raw, returned, first, failed⟩ :=
        NativeBabyBearLookupTerminal.checkJob_source_failure_cases program role sourceRole dummy
          finished.inputs.source point projected job helperValue sum identity sourceState parameters sourceFuel
          requests finished.inputs.source.query rfl data.sourceValues openings request registered slots claimsFit
          sourceFramed world next after coherent collected (batchesFit afterHelpers after collected) opened
          jobChecked wrong sourceCalibrated (sourceLog.trans included) safe
      obtain ⟨_, _, _, profileEq⟩ := ancestry
      change sourceState.parent.profile = parent.profile at profileEq
      rw [profileEq] at failed
      rcases failed with receipt | field | sparse
      · obtain ⟨quote, parsed, unseen, receipt⟩ := receipt
        exact Or.inl ⟨_, quote, first, parsed, unseen, receipt⟩
      · obtain ⟨position, _, field⟩ := field
        exact Or.inr (Or.inl ⟨position, field⟩)
      · exact Or.inr (Or.inr ⟨first.position, sparse⟩)

open NativeRootExtensionMentions (ExtendsWithoutKeySwitch) in
/-- An accepted registered verification preserves the earlier key-switch binding
through the child, helper openings, claim collection, and source openings. -/
theorem verify_withoutKeySwitch
    (params : Parameters) (helper : BatchParameters) (registry : Registry)
    (data : Data) (parent : Transcript) (helperFuel sourceFuel : ℕ)
    (helpers : List (NativeBabyBearSingleOpening.Responses × List NativeBabyBearColumnAuthentication.Column))
    (openings : List NativeBabyBearBatchTranscript.SourceOpening) (world : World)
    (prepareFits : PrepareFramesFit data registry)
    (groupFits : (NativeBabyBearLookupChild.grouped data.requests).length < TranscriptFrame.lengthLimit)
    (flatFits : (NativeBabyBearColumnAuthentication.rowCodec.encode
      ⟨NativeBabyBearLookupChild.multiplicities data.requests, data.flatFits⟩).length < TranscriptFrame.lengthLimit)
    (openingFits : ∀ state requests finished,
      (run (prepare params helper registry data helpers.length parent) world).run.1 = some state →
      NativeBabyBearLookupChild.wireRequests data.requests = some requests →
      (run (NativeBabyBearLookupChild.program params data state.parent) world).run.1 = some finished →
      (∀ items, NativeBabyBearSingleOpening.checkedHelperItems (data.requests.val.map Request.repetitions)
        data.roots.val finished.inputs.helperClaims helpers = some items →
        ∀ item ∈ items, (NativeBabyBearSingleOpening.queryBytes item.root finished.inputs.helperQuery item.claim).length <
          TranscriptFrame.lengthLimit ∧
          (NativeBabyBearSingleOpening.responsesCodec.encode item.responses).length < TranscriptFrame.lengthLimit) ∧
      NativeBabyBearBatchTranscript.LookupClaimFramesFit finished.inputs.source.query data.sourceValues ∧
      (∀ next after,
        (run (NativeBabyBearBatchTranscript.collectSourceClaims { state with parent := next }
          (fun slot => ((registry.val[slot]?).map Source.parameters).getD helper)
          requests finished.inputs.source.query data.sourceValues) world).run.1 = some after →
        NativeBabyBearBatchTranscript.SourceFramesFit after.state openings))
    (next : Transcript)
    (accepted : (run (verify params helper registry data parent helperFuel sourceFuel helpers openings) world).run.1 = some next) :
    ExtendsWithoutKeySwitch parent next := by
  let parameters := fun (slot : ℕ) => ((registry.val[slot]?).map Source.parameters).getD helper
  obtain ⟨state, requests, finished, afterHelpers, prepared, wired, childDone, helperDone, opened, _, _, _⟩ :=
    acceptedVerify_sourceRun params helper registry data parent helperFuel sourceFuel helpers openings world next accepted
  obtain ⟨helpersFit, claimsFit, batchesFit⟩ := openingFits state requests finished prepared wired childDone
  have preflight := prepare_withoutKeySwitch params helper registry data helpers.length parent world
    state prepareFits prepared
  have child := NativeBabyBearLookupChild.program_withoutKeySwitch params data state.parent world finished
    groupFits flatFits childDone
  have helperExt := NativeBabyBearOpeningLineage.verifySharedHelpers_withoutKeySwitch helper helperFuel
    finished.inputs.helperQuery (data.requests.val.map Request.repetitions) data.roots.val
    finished.inputs.helperClaims helpers finished.parent world afterHelpers helpersFit helperDone
  let sourceState := { state with parent := afterHelpers }
  let claims := NativeBabyBearBatchTranscript.collectSourceClaims sourceState parameters requests
    finished.inputs.source.query data.sourceValues
  change (run (NativeBabyBearBatchTranscript.verifyLookupSources sourceState parameters sourceFuel requests
    finished.inputs.source.query data.sourceValues openings) world).run.1 = some next at opened
  unfold NativeBabyBearBatchTranscript.verifyLookupSources at opened
  rw [OracleProgram.run_bind, ObservationReplay.run_bind] at opened
  change (run ((run claims world).run.1.elim (.pure none) _) world).run.1 = some next at opened
  cases collected : (run claims world).run.1 with
  | none => rw [collected] at opened; contradiction
  | some after =>
    rw [collected, Option.elim_some] at opened
    have claimExt := NativeBabyBearBatchTranscript.collectSourceClaims_withoutKeySwitch sourceState parameters requests
      finished.inputs.source.query data.sourceValues after world claimsFit collected
    have batchExt := NativeBabyBearBatchTranscript.sourceRegistry_withoutKeySwitch after.state
      (fun slot => parameters slot.val) sourceFuel openings (batchesFit afterHelpers after collected) world next opened
    exact ((((preflight.trans child).trans helperExt).trans claimExt).trans batchExt)

theorem verify_extends
    (params : Parameters) (helper : BatchParameters) (registry : Registry)
    (data : Data) (parent : Transcript) (helperFuel sourceFuel : ℕ)
    (helpers : List (NativeBabyBearSingleOpening.Responses × List NativeBabyBearColumnAuthentication.Column))
    (openings : List NativeBabyBearBatchTranscript.SourceOpening) (world : World)
    (prepareFits : PrepareFramesFit data registry)
    (groupFits : (NativeBabyBearLookupChild.grouped data.requests).length < TranscriptFrame.lengthLimit)
    (flatFits : (NativeBabyBearColumnAuthentication.rowCodec.encode
      ⟨NativeBabyBearLookupChild.multiplicities data.requests, data.flatFits⟩).length < TranscriptFrame.lengthLimit)
    (openingFits : ∀ state requests finished,
      (run (prepare params helper registry data helpers.length parent) world).run.1 = some state →
      NativeBabyBearLookupChild.wireRequests data.requests = some requests →
      (run (NativeBabyBearLookupChild.program params data state.parent) world).run.1 = some finished →
      (∀ items, NativeBabyBearSingleOpening.checkedHelperItems (data.requests.val.map Request.repetitions)
        data.roots.val finished.inputs.helperClaims helpers = some items →
        ∀ item ∈ items, (NativeBabyBearSingleOpening.queryBytes item.root finished.inputs.helperQuery item.claim).length <
          TranscriptFrame.lengthLimit ∧
          (NativeBabyBearSingleOpening.responsesCodec.encode item.responses).length < TranscriptFrame.lengthLimit) ∧
      NativeBabyBearBatchTranscript.LookupClaimFramesFit finished.inputs.source.query data.sourceValues ∧
      (∀ next after,
        (run (NativeBabyBearBatchTranscript.collectSourceClaims { state with parent := next }
          (fun slot => ((registry.val[slot]?).map Source.parameters).getD helper)
          requests finished.inputs.source.query data.sourceValues) world).run.1 = some after →
        NativeBabyBearBatchTranscript.SourceFramesFit after.state openings))
    (next : Transcript)
    (accepted : (run (verify params helper registry data parent helperFuel sourceFuel helpers openings) world).run.1 = some next) :
    NativeTranscriptExtension.Extends parent next := by
  exact (verify_withoutKeySwitch params helper registry data parent helperFuel sourceFuel helpers openings world
    prepareFits groupFits flatFits openingFits next accepted).extends

/-- A helper value at its original ordinal identifies the exact
single opening in the accepted registered verifier trace. -/
theorem acceptedVerify_helperCall
    (params : Parameters) (helper : BatchParameters) (registry : Registry)
    (data : Data) (parent : Transcript) (helperFuel sourceFuel : ℕ)
    (helpers : List (NativeBabyBearSingleOpening.Responses × List NativeBabyBearColumnAuthentication.Column))
    (openings : List NativeBabyBearBatchTranscript.SourceOpening) (world : World)
    (framed : NativeTranscriptFraming.Framed parent) (prepareFits : PrepareFramesFit data registry)
    (groupFits : (NativeBabyBearLookupChild.grouped data.requests).length < TranscriptFrame.lengthLimit)
    (flatFits : (NativeBabyBearColumnAuthentication.rowCodec.encode
      ⟨NativeBabyBearLookupChild.multiplicities data.requests, data.flatFits⟩).length < TranscriptFrame.lengthLimit)
    (openingFits : ∀ state requests finished,
      (run (prepare params helper registry data helpers.length parent) world).run.1 = some state →
      NativeBabyBearLookupChild.wireRequests data.requests = some requests →
      (run (NativeBabyBearLookupChild.program params data state.parent) world).run.1 = some finished →
      (∀ items, NativeBabyBearSingleOpening.checkedHelperItems (data.requests.val.map Request.repetitions)
        data.roots.val finished.inputs.helperClaims helpers = some items →
        ∀ item ∈ items, (NativeBabyBearSingleOpening.queryBytes item.root finished.inputs.helperQuery item.claim).length <
          TranscriptFrame.lengthLimit ∧
          (NativeBabyBearSingleOpening.responsesCodec.encode item.responses).length < TranscriptFrame.lengthLimit) ∧
      NativeBabyBearBatchTranscript.LookupClaimFramesFit finished.inputs.source.query data.sourceValues ∧
      (∀ next after,
        (run (NativeBabyBearBatchTranscript.collectSourceClaims { state with parent := next }
          (fun slot => ((registry.val[slot]?).map Source.parameters).getD helper)
          requests finished.inputs.source.query data.sourceValues) world).run.1 = some after →
        NativeBabyBearBatchTranscript.SourceFramesFit after.state openings))
    (next : Transcript)
    (accepted : (run (verify params helper registry data parent helperFuel sourceFuel helpers openings) world).run.1 = some next)
    (index : ℕ) (root : Digest) (advertised : NativeFieldWire.BabyExtension)
    (raw : NativeBabyBearSingleOpening.Responses) (columns : List NativeBabyBearColumnAuthentication.Column)
    (atRoot : data.roots.val[index]? = some root)
    (atHelper : data.helperValues.val[index]? = some advertised)
    (atPacket : helpers[index]? = some (raw, columns)) :
    ∃ state ready terminal before,
      (run (prepare params helper registry data helpers.length parent) world).run.1 = some state ∧
      (run (NativeBabyBearLookupPrelude.prepare params.dimension data.requests data.roots params.lookupFuel
        params.equalityFuel (NativeBabyBearLookupChild.forkedBytes data state.parent world)) world).run.1 = some ready ∧
      (run (NativeBabyBearScalarBatch.verify ready.statement data.proof params.scalarFuel ready.transcript) world).run.1 =
        some terminal ∧
      NativeTranscriptExtension.Extends parent before ∧ NativeTranscriptFraming.Framed before ∧
      ∃ pointFits : terminal.point.length < 2 ^ 64,
        let query := NativeBabyBearLookupProjection.helperQuery params.helperPadding params.helperFits terminal.point pointFits
        let claim := NativeBabyBearLookupProjection.helperClaim params.helperPadding params.helperFits
          (NativeFieldWire.babyExtensionValue advertised)
        (NativeBabyBearSingleOpening.queryBytes root query claim).length < TranscriptFrame.lengthLimit ∧
        (NativeBabyBearSingleOpening.responsesCodec.encode raw).length < TranscriptFrame.lengthLimit ∧
        (run (NativeBabyBearSingleOpening.verifyFromParameters helper helperFuel query claim raw before root columns)
          world).run.1 = true ∧
        (run (NativeBabyBearSingleOpening.verifyFromParameters helper helperFuel query claim raw before root columns)
          world).run.2.Sublist (run (verify params helper registry data parent helperFuel sourceFuel helpers openings) world).run.2 := by
  obtain ⟨state, requests, finished, afterHelpers, prepared, wired, executed, helpersOpened, _, _, helperLog, _⟩ :=
    acceptedVerify_sourceRun params helper registry data parent helperFuel sourceFuel helpers openings world next accepted
  obtain ⟨ready, terminal, sampled, scalar, guarded, _, _⟩ :=
    NativeBabyBearLookupChild.program_terminal_origin params data state.parent world finished executed
  obtain ⟨pointFits, queryEq, claimsEq⟩ := NativeBabyBearLookupTerminal.guardOpeningInputs_helperProjection _ _ _ _ _
    ready.jobs data.helperValues.val data.sourceValues.val terminal finished.inputs guarded
  let claim := NativeBabyBearLookupProjection.helperClaim params.helperPadding params.helperFits
    (NativeFieldWire.babyExtensionValue advertised)
  have atClaim : finished.inputs.helperClaims[index]? = some claim := by
    rw [claimsEq, List.getElem?_map, List.getElem?_map, atHelper]
    rfl
  obtain ⟨helpersFit, _, _⟩ := openingFits state requests finished prepared wired executed
  have pre := prepare_extends params helper registry data helpers.length parent world state prepareFits prepared
  have child := NativeBabyBearLookupChild.program_extends params data state.parent world finished groupFits flatFits executed
  have childFramed := NativeTranscriptFraming.of_extension framed (pre.trans child)
  obtain ⟨before, extended, beforeFramed, queryFit, responseFit, opened, logged⟩ :=
    NativeBabyBearSingleOpening.verifySharedHelpers_call helper helperFuel finished.inputs.helperQuery
      (data.requests.val.map Request.repetitions) data.roots.val finished.inputs.helperClaims helpers finished.parent
      world afterHelpers childFramed helpersFit helpersOpened index root claim raw columns atRoot atClaim atPacket
  have included := logged.trans helperLog
  rw [queryEq] at queryFit opened included
  exact ⟨state, ready, terminal, before, prepared, sampled, scalar, pre.trans (child.trans extended),
    beforeFramed, pointFits, queryFit, responseFit, opened, included⟩

open NativeBabyBearLookupPolynomial (Tables JobEvaluation degrees truth polynomials guard_checked_truth verified_root_hit) in
open NativeBabyBearScalarBatch (Terminal verifyRounds roundStep roundMessages roundBytes Message statementBytes) in
open NativeBabyBearScalarMeaning (healingRoots healingRoots_card) in
open NativeScalarBatchWire (statementLabel roundLabel challengeLabel) in
open NativeExtensionFields (BabyBear6 babyBearBasis) in
open NativeFields (babyBearModulus) in
open NativeUsizeMessage (Usize) in
/-- A false initial comparison claim whose terminal evaluations agree
with the reference tables forces a healing root in the actual scalar run. -/
theorem acceptedVerify_scalar_root_hit (params : Parameters) (helper : BatchParameters) (registry : Registry)
    (data : Data) (parent : Transcript) (helperFuel sourceFuel : ℕ)
    (helpers : List (NativeBabyBearSingleOpening.Responses × List NativeBabyBearColumnAuthentication.Column))
    (openings : List NativeBabyBearBatchTranscript.SourceOpening) (world : World) (returned : Transcript)
    (accepted : (run (verify params helper registry data parent helperFuel sourceFuel helpers openings) world).run.1 =
      some returned)
    (tables : List (Tables params.dimension.val))
    (reference : ∀ state (finished : NativeBabyBearLookupChild.Finished params) ready (terminal : Terminal),
      (run (prepare params helper registry data helpers.length parent) world).run.1 = some state →
      (run (NativeBabyBearLookupChild.program params data state.parent) world).run.1 = some finished →
      (run (NativeBabyBearLookupPrelude.prepare params.dimension data.requests data.roots params.lookupFuel
        params.equalityFuel (NativeBabyBearLookupChild.forkedBytes data state.parent world)) world).run.1 = some ready →
      (run (NativeBabyBearScalarBatch.verify ready.statement data.proof params.scalarFuel ready.transcript) world).run.1 =
        some terminal →
      (∀ first, ready.statement.infos.val.head? = some first → first.numVariables.val = params.dimension.val) ∧
      (ready.statement.infos.val.map fun info => info.maxMultiplicands.val) = degrees tables ∧
      ready.statement.claims.val.map NativeFieldWire.babyExtensionValue ≠ truth tables [] ∧
      ∃ point : Fin params.dimension.val → BabyBear6, terminal.point = List.ofFn point ∧
        List.Forall₂ (fun table (pair : NativeBabyBearLookupTerminal.Job × BabyBear6) =>
          JobEvaluation finished.inputs.source point data.sourceValues.val table pair.1 pair.2)
          tables (ready.jobs.zip (data.helperValues.val.map NativeFieldWire.babyExtensionValue)))
    (shift : params.dimension.val < 64) :
    ∃ (ready : NativeBabyBearLookupPrelude.Ready) (terminal : Terminal) (round : ℕ) (before after : Terminal)
      (index : Usize) (packet : NativePrefixCodec.Vector Message) (state : NativeFieldVector.State),
      (run (NativeBabyBearScalarBatch.verify ready.statement data.proof params.scalarFuel ready.transcript) world).run.1 =
        some terminal ∧
      (run (NativeBabyBearScalarBatch.verify ready.statement data.proof params.scalarFuel ready.transcript) world).run.2.Sublist
        (run (verify params helper registry data parent helperFuel sourceFuel helpers openings) world).run.2 ∧
      round < params.dimension.val ∧ index.val = round ∧ roundMessages index data.proof = some packet ∧
      (run (verifyRounds data.proof params.scalarFuel round 0
        ⟨[], ready.statement.claims.val.map NativeFieldWire.babyExtensionValue,
          NativeTranscript.appendBytes ready.transcript statementLabel (statementBytes ready.statement)⟩) world).run.1 =
        some before ∧
      (run (roundStep data.proof params.scalarFuel round before) world).run.1 = some after ∧
      (run (roundStep data.proof params.scalarFuel round before) world).run.2.Sublist
        (run (verify params helper registry data parent helperFuel sourceFuel helpers openings) world).run.2 ∧
      (NativeFieldVector.driveExecute babyBearModulus params.scalarFuel (TypedFieldRequest.beginExecute babyBearModulus 6 31
        (NativeTranscript.appendBytes before.transcript roundLabel (roundBytes index packet)) challengeLabel).1 world).1 =
        .finished state after.transcript ∧
      TypedFieldRequest.scalarValue babyBearBasis state.values ∈
        healingRoots (degrees tables) packet.val before.expected (polynomials tables before.point) ∧
      (healingRoots (degrees tables) packet.val before.expected (polynomials tables before.point)).card ≤ 4 := by
  obtain ⟨state, _, finished, _, prepared, _, executed, _, _, _, _, algebraLog⟩ :=
    acceptedVerify_sourceRun params helper registry data parent helperFuel sourceFuel helpers openings world returned accepted
  obtain ⟨ready, terminal, sampled, scalar, guarded, scalarLog, _⟩ :=
    NativeBabyBearLookupChild.program_terminal_origin params data state.parent world finished executed
  obtain ⟨dimension, matching, wrong, point, pointEq, evaluated⟩ :=
    reference state finished ready terminal prepared executed sampled scalar
  have correct := guard_checked_truth params.helperPadding params.sourcePadding params.sourceVariables
    params.helperFits params.sourceFits ready.jobs data.helperValues.val data.sourceValues.val terminal finished.inputs
    guarded tables point pointEq evaluated shift
  obtain ⟨round, before, after, index, packet, fieldState, range, numbered, read, prior, step, complete, hit⟩ :=
    verified_root_hit tables ready.statement data.proof params.scalarFuel ready.transcript terminal world
      scalar dimension matching wrong correct
  have roundLog := NativeBabyBearScalarMeaning.verify_round_log ready.statement data.proof
    params.scalarFuel round ready.transcript before terminal world scalar
    (fun first head => by rw [dimension first head]; exact range) prior
  refine ⟨ready, terminal, round, before, after, index, packet, fieldState, scalar,
    scalarLog.trans algebraLog, range, numbered, read, prior, step, (roundLog.trans scalarLog).trans algebraLog, complete, hit, ?_⟩
  exact (healingRoots_card _ _ _ _).trans (NativeBabyBearLookupPolynomial.degrees_cap tables)

open NativeBrakedownCalibration (message) in
open NativeExtensionFields (BabyBear6) in
set_option maxHeartbeats 800000 in
/-- Classify a wrong advertised helper value in the ambient accepted verifier trace. -/
theorem acceptedVerify_helper_failure {A : Type} (program : Program A)
    (params : Parameters) (helper : BatchParameters) (registry : Registry)
    (data : Data) (parent : Transcript) (helperFuel sourceFuel : ℕ)
    (helpers : List (NativeBabyBearSingleOpening.Responses × List NativeBabyBearColumnAuthentication.Column))
    (openings : List NativeBabyBearBatchTranscript.SourceOpening) (world : World)
    (framed : NativeTranscriptFraming.Framed parent) (prepareFits : PrepareFramesFit data registry)
    (groupFits : (NativeBabyBearLookupChild.grouped data.requests).length < TranscriptFrame.lengthLimit)
    (flatFits : (NativeBabyBearColumnAuthentication.rowCodec.encode
      ⟨NativeBabyBearLookupChild.multiplicities data.requests, data.flatFits⟩).length < TranscriptFrame.lengthLimit)
    (openingFits : ∀ state requests finished,
      (run (prepare params helper registry data helpers.length parent) world).run.1 = some state →
      NativeBabyBearLookupChild.wireRequests data.requests = some requests →
      (run (NativeBabyBearLookupChild.program params data state.parent) world).run.1 = some finished →
      (∀ items, NativeBabyBearSingleOpening.checkedHelperItems (data.requests.val.map Request.repetitions)
        data.roots.val finished.inputs.helperClaims helpers = some items →
        ∀ item ∈ items, (NativeBabyBearSingleOpening.queryBytes item.root finished.inputs.helperQuery item.claim).length <
          TranscriptFrame.lengthLimit ∧
          (NativeBabyBearSingleOpening.responsesCodec.encode item.responses).length < TranscriptFrame.lengthLimit) ∧
      NativeBabyBearBatchTranscript.LookupClaimFramesFit finished.inputs.source.query data.sourceValues ∧
      (∀ next after,
        (run (NativeBabyBearBatchTranscript.collectSourceClaims { state with parent := next }
          (fun slot => ((registry.val[slot]?).map Source.parameters).getD helper)
          requests finished.inputs.source.query data.sourceValues) world).run.1 = some after →
        NativeBabyBearBatchTranscript.SourceFramesFit after.state openings))
    (next : Transcript)
    (accepted : (run (verify params helper registry data parent helperFuel sourceFuel helpers openings) world).run.1 = some next)
    (index : ℕ) (root : Digest) (advertised : NativeFieldWire.BabyExtension)
    (raw : NativeBabyBearSingleOpening.Responses) (columns : List NativeBabyBearColumnAuthentication.Column)
    (atRoot : data.roots.val[index]? = some root)
    (atHelper : data.helperValues.val[index]? = some advertised)
    (atPacket : helpers[index]? = some (raw, columns))
    (role : NativeBrakedownCalibration.Role) (helperRole : role = .helper ∨ role = .finalHelper)
    (dummy : Digest)
    (padding : params.helperPadding = 0)
    (point : Fin (left .babyBear role + (roleVariables .babyBear role - left .babyBear role)) → BabyBear6)
    (pointEq : ∀ state ready (terminal : NativeBabyBearScalarBatch.Terminal),
      (run (prepare params helper registry data helpers.length parent) world).run.1 = some state →
      (run (NativeBabyBearLookupPrelude.prepare params.dimension data.requests data.roots params.lookupFuel
        params.equalityFuel (NativeBabyBearLookupChild.forkedBytes data state.parent world)) world).run.1 = some ready →
      (run (NativeBabyBearScalarBatch.verify ready.statement data.proof params.scalarFuel ready.transcript) world).run.1 =
        some terminal → terminal.point = List.ofFn point)
    (built : NativeBrakedownParameters.build NativeGoldBlockCode.description helper =
      some (ClosedByteMachineBabyBearFieldWork.roleGeometry role))
    (widthEq : helper.width.val = 6)
    (leftEq : helper.leftVariables.val = left .babyBear role)
    (blocksEq : helper.code.messageBlocks.val = message .babyBear role)
    (power : helper.code.blocks.val = 2 ^ (ClosedByteMachineBabyBearFieldWork.roleGeometry role).height)
    (quota : 544 ≤ helper.queries.val)
    (included : (run (verify params helper registry data parent helperFuel sourceFuel helpers openings) world).run.2.Sublist
      (run program world).run.2)
    (safe : CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2)
    (mismatch : NativeBabyBearLookupTerminal.HelperReferenceMismatch program world role helperRole dummy root
      point (NativeFieldWire.babyExtensionValue advertised)) :
    NativeBabyBearLookupTerminal.HelperOpeningFailure program world parent.profile dummy := by
  cases params with
  | mk dimension helperPadding sourcePadding sourceVariables helperFits sourceFits lookupFuel equalityFuel scalarFuel =>
    dsimp only at padding
    subst helperPadding
    let params : Parameters := ⟨dimension, 0, sourcePadding, sourceVariables, helperFits, sourceFits,
      lookupFuel, equalityFuel, scalarFuel⟩
    obtain ⟨state, ready, terminal, before, prepared, sampled, scalar, extended, framedBefore,
      pointFits, queryFit, responseFit, opened, logged⟩ :=
      acceptedVerify_helperCall params helper registry data parent helperFuel sourceFuel helpers openings world
        framed prepareFits groupFits flatFits openingFits next accepted index root advertised raw columns atRoot atHelper atPacket
    have actual := pointEq state ready terminal prepared sampled scalar
    obtain ⟨frames, encoded, valid⟩ := framedBefore
    obtain ⟨_, _, _, profileEq⟩ := extended
    revert queryFit opened logged pointFits
    rw [actual]
    intro pointFits queryFit opened logged
    have failed := NativeBabyBearLookupTerminal.accepted_helper_failure program world helper role helperRole helperFuel
      helperFits point pointFits (NativeFieldWire.babyExtensionValue advertised) raw before dummy root columns
      built widthEq leftEq blocksEq power quota frames encoded valid queryFit responseFit opened (logged.trans included)
      safe mismatch
    rwa [profileEq] at failed

open ClosedByteMachineBabyBearFieldWork (OpeningKeyBudget roleGeometry roleRate) in
/-- Budgets cover every run. On a safe accepting run, the indexed
terminal mismatch also supplies the ordering and failure witnesses. -/
theorem verify_source_security_coverage {A : Type} (program : Program A) (params : Parameters) (helper : BatchParameters) (registry : Registry)
    (helperRole role : NativeBrakedownCalibration.Role) (sourceRole : role = .source ∨ role = .finalSource)
    (dummy : Digest) (data : Data) (parent : Transcript) (helperFuel sourceFuel : ℕ)
    (helpers : List (NativeBabyBearSingleOpening.Responses × List NativeBabyBearColumnAuthentication.Column))
    (openings : List NativeBabyBearBatchTranscript.SourceOpening) (world : World)
    (framed : NativeTranscriptFraming.Framed parent) (prepareFits : PrepareFramesFit data registry)
    (groupFits : (NativeBabyBearLookupChild.grouped data.requests).length < TranscriptFrame.lengthLimit)
    (flatFits : (NativeBabyBearColumnAuthentication.rowCodec.encode
      ⟨NativeBabyBearLookupChild.multiplicities data.requests, data.flatFits⟩).length < TranscriptFrame.lengthLimit)
    (rootsFit : (NativeRootMessage.encode data.roots.val data.roots.property).length < TranscriptFrame.lengthLimit)
    (statementFits : ∀ state ready,
      (run (prepare params helper registry data helpers.length parent) world).run.1 = some state →
      (run (NativeBabyBearLookupPrelude.prepare params.dimension data.requests data.roots params.lookupFuel
        params.equalityFuel (NativeBabyBearLookupChild.forkedBytes data state.parent world)) world).run.1 = some ready →
      (NativeBabyBearScalarBatch.statementBytes ready.statement).length < TranscriptFrame.lengthLimit)
    (roundFits : ∀ index messages, NativeBabyBearScalarBatch.roundMessages index data.proof = some messages →
      (NativeBabyBearScalarBatch.roundBytes index messages).length < TranscriptFrame.lengthLimit)
    (terminalFits : (NativeBabyBearLookupChild.terminalBytes data.sourceValues data.helperValues).length <
      TranscriptFrame.lengthLimit)
    (helperBuilt : NativeBrakedownParameters.build NativeGoldBlockCode.description helper = some (roleGeometry helperRole))
    (calibrated : ∀ slot < registry.val.length,
      SourceBatchCalibration role (((registry.val[slot]?).map Source.parameters).getD helper))
    (padding : params.sourcePadding = 2)
    (dimensions : params.sourceVariables = left .babyBear role + (roleVariables .babyBear role - left .babyBear role))
    (openingFits : ∀ state requests finished,
      (run (prepare params helper registry data helpers.length parent) world).run.1 = some state →
      NativeBabyBearLookupChild.wireRequests data.requests = some requests →
      (run (NativeBabyBearLookupChild.program params data state.parent) world).run.1 = some finished →
      (∀ items, NativeBabyBearSingleOpening.checkedHelperItems (data.requests.val.map Request.repetitions)
        data.roots.val finished.inputs.helperClaims helpers = some items →
        ∀ item ∈ items, (NativeBabyBearSingleOpening.queryBytes item.root finished.inputs.helperQuery item.claim).length <
          TranscriptFrame.lengthLimit ∧
          (NativeBabyBearSingleOpening.responsesCodec.encode item.responses).length < TranscriptFrame.lengthLimit) ∧
      NativeBabyBearBatchTranscript.LookupClaimFramesFit finished.inputs.source.query data.sourceValues ∧
      (∀ next after,
        (run (NativeBabyBearBatchTranscript.collectSourceClaims { state with parent := next }
          (fun slot => ((registry.val[slot]?).map Source.parameters).getD helper)
          requests finished.inputs.source.query data.sourceValues) world).run.1 = some after →
        NativeBabyBearBatchTranscript.SourceFramesFit after.state openings))
    (included : (run (verify params helper registry data parent helperFuel sourceFuel helpers openings) world).run.2.Sublist
      (run program world).run.2) :
    let verifier := verify params helper registry data parent helperFuel sourceFuel helpers openings
    let indices := min openings.length registry.val.length
    OpeningKeyBudget parent.profile verifier world
      (((data.requests.val.map Request.repetitions).sum : ENNReal) * roleRate helperRole +
        (indices : ENNReal) * roleRate role) ∧
    NativeBabyBearBatchIndexKey.KeyBudget verifier world indices ∧
    (∀ next, (run verifier world).run.1 = some next →
      TerminalSourceMismatch program world params helper registry data parent helpers.length role sourceRole dummy →
      CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
        (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2 →
      NativeBabyBearBatchIndexKey.FieldBeforeIndex (run verifier world).run.2 ∧
      SourceOpeningFailure program world parent.profile dummy role) := by
  refine ⟨verify_openingKeyBudget params helper registry helperRole role helperBuilt
    (fun slot inside => (calibrated slot inside).built) data parent helperFuel sourceFuel helpers openings
    world framed prepareFits groupFits flatFits rootsFit statementFits roundFits terminalFits openingFits,
    verify_batchIndexKeyBudget_min params helper registry data parent helperFuel sourceFuel helpers openings
      world framed prepareFits groupFits flatFits rootsFit statementFits roundFits terminalFits openingFits, ?_⟩
  intro next accepted mismatch safe
  exact ⟨acceptedVerify_fieldBeforeIndex params helper registry data parent helperFuel sourceFuel helpers openings
    world framed prepareFits groupFits flatFits rootsFit statementFits roundFits terminalFits openingFits next accepted,
    acceptedVerify_source_failure program params helper registry role sourceRole dummy data parent helperFuel sourceFuel
      helpers openings world framed prepareFits groupFits flatFits openingFits next accepted included
      padding dimensions calibrated mismatch safe⟩


end

open MeasureTheory ProbabilityTheory in
open ClosedByteMachine (Instruction State Tape take initialise) in
open InputIndexedOracle (law) in
/-- The ordered verifier trace lets the receipt bound charge all early
canonical batch reads to the attacker, even inside a composed verifier. -/
theorem ordered_early_receipt_le_work {A : Type} (code : List Instruction)
    (publicData : Input) (privateData : Tape → Input) (verify : State → Program A) (profile : Digest) :
    law {world | ∃ fuel input quote,
      let attacker := take code publicData fuel (initialise code privateData)
      let composed := OracleProgram.bind attacker verify
      ∃ first : ProgramFirstStreamRead.First composed world input,
        NativeBabyBearBatchIndexKey.parse input = some quote ∧
        CausalStreamExposure.seen (OracleProgram.runPrefix first.position composed world).run.2 quote.fieldKey = false ∧
        NativeBabyBearBatchIndexKey.FieldBeforeIndex (run (verify (run attacker world).run.1) world).run.2 ∧
        NativeBabyBearBatchRoot.receiptQuoteEvent
          (NativeBabyBearBatchRoot.selectAnyReceiptQuote OracleProgramMachine.step profile)
          (OracleProgram.runPrefix first.position composed world).run world} ≤
      (1 / (2 : ENNReal)^142) * ClosedByteMachineWork.expectedWork code publicData privateData := by
  refine (measure_mono ?_).trans
    (ClosedByteMachineBabyBearReceiptWork.handoff_receipt_le_work code publicData privateData verify profile)
  rintro world ⟨fuel, input, quote, first, parsed, unseen, ordered, receipt⟩
  let attacker := take code publicData fuel (initialise code privateData)
  have touched := NativeBabyBearBatchIndexKey.early_read_attacker_owned attacker verify world input quote
    parsed first unseen ordered
  refine ⟨fuel, input, first, ?_, receipt⟩
  simpa only [ClosedByteMachineGoldRisk.history_run, ClosedByteMachineGoldRisk.packet, attacker] using touched


open MeasureTheory ProbabilityTheory in
open ClosedByteMachine (Instruction State Tape take initialise) in
open InputIndexedOracle (law) in
open ClosedByteMachineBabyBearFieldWork (OpeningKeyBudget event fromRequest verifierCandidateUsing decodeOpeningFieldRequest) in
/-- The three native source-mismatch events share the closed-machine
attacker work and the verifier's separate field and index key budgets. -/
theorem source_opening_events_le_work {A : Type} (code : List Instruction)
    (publicData : Input) (privateData : Tape → Input) (fuel : ℕ) (verify : State → Program A)
    (profile dummy : Digest) (role : NativeBrakedownCalibration.Role)
    (fieldBudget : ENNReal) (indexBudget : ℕ)
    (fieldCovered : ∀ world, OpeningKeyBudget profile
      (verify (run (take code publicData fuel (initialise code privateData)) world).run.1) world fieldBudget)
    (indexCovered : ∀ world, NativeBabyBearBatchIndexKey.KeyBudget
      (verify (run (take code publicData fuel (initialise code privateData)) world).run.1) world indexBudget) :
    let attacker := take code publicData fuel (initialise code privateData)
    let composed := OracleProgram.bind attacker verify
    let receipts : Set World := {world | ∃ input quote,
      ∃ first : ProgramFirstStreamRead.First composed world input,
        NativeBabyBearBatchIndexKey.parse input = some quote ∧
        CausalStreamExposure.seen (OracleProgram.runPrefix first.position composed world).run.2 quote.fieldKey = false ∧
        NativeBabyBearBatchIndexKey.FieldBeforeIndex (run (verify (run attacker world).run.1) world).run.2 ∧
        NativeBabyBearBatchRoot.receiptQuoteEvent
          (NativeBabyBearBatchRoot.selectAnyReceiptQuote OracleProgramMachine.step profile)
          (OracleProgram.runPrefix first.position composed world).run world}
    let fields : Set World := {world | ∃ position,
      event dummy OracleProgramMachine.step (fromRequest dummy (verifierCandidateUsing (decodeOpeningFieldRequest profile)))
        (OracleProgram.runPrefix position composed world).run world}
    let columns : Set World := {world | ∃ position,
      NativeBabyBearBatchIndexKey.sparseEventAt composed profile dummy role position world}
    let work := ClosedByteMachineWork.expectedWork code publicData privateData
    law (receipts ∪ fields ∪ columns) ≤
      (1 / (2 : ENNReal)^142) * work +
        (ClosedByteMachineBabyBearFieldWork.rate * work + fieldBudget) +
        (1 / (2 : ENNReal)^141) * (work + indexBudget) := by
  intro attacker composed receipts fields columns work
  have receiptBound : law receipts ≤ (1 / (2 : ENNReal)^142) * work := by
    refine (measure_mono ?_).trans (ordered_early_receipt_le_work code publicData privateData verify profile)
    rintro world ⟨input, quote, first, parsed, unseen, ordered, receipt⟩
    exact ⟨fuel, input, quote, first, parsed, unseen, ordered, receipt⟩
  have fieldBound : law fields ≤ ClosedByteMachineBabyBearFieldWork.rate * work + fieldBudget :=
    ClosedByteMachineBabyBearFieldWork.composed_opening_lifetime_le_work_add_budget code publicData privateData
      fuel verify dummy profile fieldBudget fieldCovered
  have columnBound : law columns ≤ (1 / (2 : ENNReal)^141) * (work + indexBudget) :=
    NativeBabyBearBatchIndexKey.sparse_lifetime_le_work_add_budget code publicData privateData
      fuel verify profile dummy role indexBudget indexCovered
  exact (measure_union_le _ _).trans (add_le_add
    ((measure_union_le _ _).trans (add_le_add receiptBound fieldBound)) columnBound)


open MeasureTheory ProbabilityTheory in
open ClosedByteMachine (Instruction State Tape take initialise) in
open InputIndexedOracle (law) in
open ClosedByteMachineBabyBearFieldWork (OpeningKeyBudget) in
/-- A terminal mismatch in an ordered, safe run is charged through the
source-opening failure events in the composed attacker/verifier log. -/
theorem terminal_source_mismatch_le_work {A : Type} (code : List Instruction)
    (publicData : Input) (privateData : Tape → Input) (fuel : ℕ) (verify : State → Program A)
    (profile dummy : Digest) (role : NativeBrakedownCalibration.Role)
    (fieldBudget : ENNReal) (indexBudget : ℕ) (mismatch : Set World)
    (fieldCovered : ∀ world, OpeningKeyBudget profile
      (verify (run (take code publicData fuel (initialise code privateData)) world).run.1) world fieldBudget)
    (indexCovered : ∀ world, NativeBabyBearBatchIndexKey.KeyBudget
      (verify (run (take code publicData fuel (initialise code privateData)) world).run.1) world indexBudget)
    (fails : ∀ world ∈ mismatch, let attacker := take code publicData fuel (initialise code privateData)
      NativeBabyBearBatchIndexKey.FieldBeforeIndex (run (verify (run attacker world).run.1) world).run.2 ∧
      SourceOpeningFailure (OracleProgram.bind attacker verify) world profile dummy role) :
    let work := ClosedByteMachineWork.expectedWork code publicData privateData
    law mismatch ≤ (1 / (2 : ENNReal)^142) * work +
      (ClosedByteMachineBabyBearFieldWork.rate * work + fieldBudget) +
      (1 / (2 : ENNReal)^141) * (work + indexBudget) := by
  refine (measure_mono ?_).trans (source_opening_events_le_work code publicData privateData fuel verify
    profile dummy role fieldBudget indexBudget fieldCovered indexCovered)
  intro world member
  rcases fails world member with ⟨ordered, receipt | field | column⟩
  · obtain ⟨input, quote, first, parsed, unseen, witnessed⟩ := receipt
    exact Or.inl (Or.inl ⟨input, quote, first, parsed, unseen, ordered, witnessed⟩)
  · exact Or.inl (Or.inr field)
  · exact Or.inr column


/-- The verifier invocation selected from the attacker handoff. -/
structure Invocation where
  params : Parameters
  helper : BatchParameters
  registry : Registry
  data : Data
  parent : Transcript
  helperFuel : ℕ
  sourceFuel : ℕ
  helpers : List (NativeBabyBearSingleOpening.Responses × List NativeBabyBearColumnAuthentication.Column)
  openings : List NativeBabyBearBatchTranscript.SourceOpening

def Invocation.program (call : Invocation) : Program (Option Transcript) :=
  verify call.params call.helper call.registry call.data call.parent call.helperFuel call.sourceFuel
    call.helpers call.openings

def Invocation.indexBudget (call : Invocation) : ℕ :=
  min call.openings.length call.registry.val.length

open ClosedByteMachineBabyBearFieldWork (roleRate) in
def Invocation.fieldBudget (call : Invocation) (helperRole role : NativeBrakedownCalibration.Role) : ENNReal :=
  (((call.data.requests.val.map Request.repetitions).sum : ℕ) : ENNReal) * roleRate helperRole +
    (call.indexBudget : ENNReal) * roleRate role

open ClosedByteMachineBabyBearFieldWork (roleRate) in
theorem Invocation.budgets_le (call : Invocation) (helperRole role : NativeBrakedownCalibration.Role)
    (repetitions slots : ℕ)
    (helperCap : (call.data.requests.val.map Request.repetitions).sum ≤ repetitions)
    (sourceCap : call.registry.val.length ≤ slots) :
    call.fieldBudget helperRole role ≤
      (repetitions : ENNReal) * roleRate helperRole + (slots : ENNReal) * roleRate role ∧
    call.indexBudget ≤ slots := by
  have indexCap : call.indexBudget ≤ slots := (Nat.min_le_right _ _).trans sourceCap
  exact ⟨add_le_add (mul_le_mul' (Nat.cast_le.mpr helperCap) le_rfl)
    (mul_le_mul' (Nat.cast_le.mpr indexCap) le_rfl), indexCap⟩

section

local instance : DecidableEq Digest := NativeGoldColumnAuthentication.digestDecidableEq

open MeasureTheory ProbabilityTheory in
open ClosedByteMachine (Instruction State Tape take initialise) in
open InputIndexedOracle (law) in
open ClosedByteMachineBabyBearFieldWork (OpeningKeyBudget) in
/-- Charge the actual accepting mismatch event for proof data selected
at the handoff. The uniform caps can exceed the invocation's budgets. -/
theorem registered_terminal_source_mismatch_le_work (code : List Instruction)
    (publicData : Input) (privateData : Tape → Input) (fuel : ℕ)
    (invocation : ClosedByteMachine.State → Invocation)
    (profile dummy : Digest)
    (helperRole role : NativeBrakedownCalibration.Role) (sourceRole : role = .source ∨ role = .finalSource)
    (fieldBudget : ENNReal) (indexBudget : ℕ)
    (covered : ∀ world,
      let attacker := take code publicData fuel (initialise code privateData)
      let call := invocation (run attacker world).run.1
      let program := OracleProgram.bind attacker (fun state => (invocation state).program)
      call.parent.profile = profile ∧
      call.fieldBudget helperRole role ≤ fieldBudget ∧ call.indexBudget ≤ indexBudget ∧
      OpeningKeyBudget call.parent.profile call.program world (call.fieldBudget helperRole role) ∧
      NativeBabyBearBatchIndexKey.KeyBudget call.program world call.indexBudget ∧
      (∀ next, (run call.program world).run.1 = some next →
        TerminalSourceMismatch program world call.params call.helper call.registry call.data call.parent
          call.helpers.length role sourceRole dummy →
        CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
          (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2 →
        NativeBabyBearBatchIndexKey.FieldBeforeIndex (run call.program world).run.2 ∧
        SourceOpeningFailure program world call.parent.profile dummy role)) :
    let attacker := take code publicData fuel (initialise code privateData)
    let program := OracleProgram.bind attacker (fun state => (invocation state).program)
    let work := ClosedByteMachineWork.expectedWork code publicData privateData
    law {world |
      let call := invocation (run attacker world).run.1
      (∃ next : Transcript, (run program world).run.1 = some next) ∧
      TerminalSourceMismatch program world call.params call.helper call.registry call.data call.parent
        call.helpers.length role sourceRole dummy ∧
      CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
        (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2}
      ≤ (1 / (2 : ENNReal)^142) * work + (ClosedByteMachineBabyBearFieldWork.rate * work + fieldBudget) +
        (1 / (2 : ENNReal)^141) * (work + indexBudget) := by
  intro attacker program work
  apply terminal_source_mismatch_le_work code publicData privateData fuel (fun state => (invocation state).program)
    profile dummy role fieldBudget indexBudget
  · intro world
    obtain ⟨profileEq, cap, _, field, _, _⟩ := covered world
    rw [profileEq] at field
    obtain ⟨keys, weight, selected⟩ := field
    exact ⟨keys, weight.trans cap, selected⟩
  · intro world
    obtain ⟨_, _, cap, _, indices, _⟩ := covered world
    obtain ⟨keys, count, selected⟩ := indices
    exact ⟨keys, count.trans cap, selected⟩
  · intro world hit
    obtain ⟨⟨next, accepted⟩, mismatch, safe⟩ := hit
    obtain ⟨profileEq, _, _, _, _, sound⟩ := covered world
    change (run (OracleProgram.bind attacker (fun state => (invocation state).program)) world).run.1 = some next at accepted
    rw [OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
    obtain ⟨ordered, failed⟩ := sound next accepted mismatch safe
    rw [profileEq] at failed
    exact ⟨ordered, failed⟩

end


open ClosedByteMachineBabyBearFieldWork (rate roleRate) in
/-- Charge one blind lookup per half and one final lookup. The blind
registries contain four digits and five borrows each. The final
registry contains seven digits and eight borrows. -/
theorem representative_source_mismatch_sum_le (work : ENNReal) (initial : 4 ≤ work) :
    let cost := fun (fields : ENNReal) (indices : ℕ) =>
      (1 / (2 : ENNReal)^142) * work + (rate * work + fields) +
        (1 / (2 : ENNReal)^141) * (work + indices)
    cost (4 * roleRate .helper + 9 * roleRate .source) 9 +
      cost (4 * roleRate .helper + 9 * roleRate .source) 9 +
      cost (7 * roleRate .finalHelper + 15 * roleRate .finalSource) 15 ≤
        (1 / (2 : ENNReal)^134) * work := by
  intro cost
  let receipt : NNReal := 1 / 2^142
  let field : NNReal := 1 / 2^137
  let column : NNReal := 1 / 2^141
  let blindField : NNReal := 4 * field + 9 * (1 / 2^199)
  let finalField : NNReal := 7 * (1 / 2^157) + 15 * (1 / 2^207)
  let constant : NNReal := 2 * blindField + finalField + 33 * column
  let coefficient : NNReal := 3 * (receipt + field + column)
  have numeric : coefficient + constant / 4 ≤ 1 / 2^134 := by
    rw [← NNReal.coe_le_coe]
    dsimp [coefficient, constant, blindField, finalField, receipt, field, column]
    norm_num
  have lift : (↑coefficient : ENNReal) + (↑(constant / 4) : ENNReal) ≤ 1 / 2^134 := by
    have cast := ENNReal.coe_le_coe.mpr numeric
    simpa only [ENNReal.coe_add, ENNReal.coe_div (by positivity : (2 : NNReal)^134 ≠ 0),
      ENNReal.coe_pow, ENNReal.coe_one, ENNReal.coe_ofNat] using cast
  have paid : (↑constant : ENNReal) ≤ (↑(constant / 4) : ENNReal) * work := by
    have normalized : constant / 4 * 4 = constant := div_mul_cancel₀ _ (by norm_num)
    calc
      (↑constant : ENNReal) = (↑(constant / 4) : ENNReal) * 4 := by
        simpa only [ENNReal.coe_mul, ENNReal.coe_ofNat] using
          congrArg (fun x : NNReal => (x : ENNReal)) normalized.symm
      _ ≤ _ := mul_le_mul' le_rfl initial
  calc
    _ = (↑coefficient : ENNReal) * work + ↑constant := by
      simp only [cost, coefficient, constant, blindField, finalField, receipt, field, column,
        rate, roleRate, NativeBabyBearBatchRandomLaw.proximityBits, ENNReal.coe_add, ENNReal.coe_mul,
        ENNReal.coe_div (by positivity : (2 : NNReal)^142 ≠ 0),
        ENNReal.coe_div (by positivity : (2 : NNReal)^137 ≠ 0),
        ENNReal.coe_div (by positivity : (2 : NNReal)^141 ≠ 0),
        ENNReal.coe_div (by positivity : (2 : NNReal)^199 ≠ 0),
        ENNReal.coe_div (by positivity : (2 : NNReal)^157 ≠ 0),
        ENNReal.coe_div (by positivity : (2 : NNReal)^207 ≠ 0),
        ENNReal.coe_pow, ENNReal.coe_one, ENNReal.coe_ofNat, Nat.cast_ofNat]
      ring
    _ ≤ (↑coefficient : ENNReal) * work + (↑(constant / 4) : ENNReal) * work := add_le_add le_rfl paid
    _ = ((↑coefficient : ENNReal) + ↑(constant / 4)) * work := (add_mul _ _ _).symm
    _ ≤ _ := mul_le_mul' lift le_rfl


open MeasureTheory in
open ClosedByteMachine (Instruction Tape) in
open InputIndexedOracle (law) in
open ClosedByteMachineBabyBearFieldWork (rate roleRate) in
/-- The three source-mismatch bounds use one common expected-work term. -/
theorem representative_source_mismatch_union_le_work (code : List Instruction)
    (publicData : Input) (privateData : Tape → Input) (leftHalf rightHalf finalLookup : Set World) :
    let work := ClosedByteMachineWork.expectedWork code publicData privateData
    let cost := fun (fields : ENNReal) (indices : ℕ) =>
      (1 / (2 : ENNReal)^142) * work + (rate * work + fields) +
        (1 / (2 : ENNReal)^141) * (work + indices)
    law leftHalf ≤ cost (4 * roleRate .helper + 9 * roleRate .source) 9 →
    law rightHalf ≤ cost (4 * roleRate .helper + 9 * roleRate .source) 9 →
    law finalLookup ≤ cost (7 * roleRate .finalHelper + 15 * roleRate .finalSource) 15 →
    law (leftHalf ∪ rightHalf ∪ finalLookup) ≤ (1 / (2 : ENNReal)^134) * work := by
  intro work cost leftBound rightBound finalBound
  have bound := (measure_union_le (leftHalf ∪ rightHalf) finalLookup).trans
    (add_le_add ((measure_union_le leftHalf rightHalf).trans (add_le_add leftBound rightBound)) finalBound)
  exact bound.trans (representative_source_mismatch_sum_le work
    (ClosedByteMachineWork.four_le_expectedWork code publicData privateData))


/-- A verifier stage takes the current transcript and may reject. Its
budgets apply to all executions, including a rejecting stage. -/
structure VerifierStage where
  runFrom : Transcript → Program (Option Transcript)
  fieldBudget : ENNReal
  indexBudget : ℕ
  columnBudget : ℕ := 0
  scalarBudget : ℕ := 0

/-- Run the actual registered lookup on the transcript supplied by the preceding stage. -/
def Invocation.stage (call : Invocation) (helperRole role : NativeBrakedownCalibration.Role) : VerifierStage :=
  ⟨fun input => ({ call with parent := input } : Invocation).program, call.fieldBudget helperRole role, call.indexBudget,
    (call.data.requests.val.map Request.repetitions).sum, min call.params.dimension.val 63⟩

/-- A stage's scalar key bound applies on every path. Any successful path
preserves the framing needed by the next stage. -/
def VerifierStage.ScalarCovered (stage : VerifierStage) (parent : Transcript) (world : World) : Prop :=
  ScalarKeyBudget (stage.runFrom parent) world stage.scalarBudget ∧
    ∀ returned, (run (stage.runFrom parent) world).run.1 = some returned →
      NativeTranscriptFraming.Framed returned

open NativeBabyBearLookupChild (grouped multiplicities forkedBytes terminalBytes) in
open NativeBabyBearColumnAuthentication (rowCodec) in
/-- The stage budget and framing follow the registered verifier at its actual input. -/
theorem Invocation.stage_scalarCoverage (call : Invocation) (helperRole role : NativeBrakedownCalibration.Role)
    (parent : Transcript) (world : World)
    (framed : NativeTranscriptFraming.Framed parent) (prepareFits : PrepareFramesFit call.data call.registry)
    (groupFits : (grouped call.data.requests).length < TranscriptFrame.lengthLimit)
    (flatFits : (rowCodec.encode ⟨multiplicities call.data.requests, call.data.flatFits⟩).length < TranscriptFrame.lengthLimit)
    (rootsFit : (NativeRootMessage.encode call.data.roots.val call.data.roots.property).length < TranscriptFrame.lengthLimit)
    (statementFits : ∀ state ready,
      (run (prepare call.params call.helper call.registry call.data call.helpers.length parent) world).run.1 = some state →
      (run (NativeBabyBearLookupPrelude.prepare call.params.dimension call.data.requests call.data.roots call.params.lookupFuel
        call.params.equalityFuel (forkedBytes call.data state.parent world)) world).run.1 = some ready →
      (NativeBabyBearScalarBatch.statementBytes ready.statement).length < TranscriptFrame.lengthLimit)
    (roundFits : ∀ index messages, NativeBabyBearScalarBatch.roundMessages index call.data.proof = some messages →
      (NativeBabyBearScalarBatch.roundBytes index messages).length < TranscriptFrame.lengthLimit)
    (terminalFits : (terminalBytes call.data.sourceValues call.data.helperValues).length < TranscriptFrame.lengthLimit)
    (openingFits : ∀ state requests finished,
      (run (prepare call.params call.helper call.registry call.data call.helpers.length parent) world).run.1 = some state →
      NativeBabyBearLookupChild.wireRequests call.data.requests = some requests →
      (run (NativeBabyBearLookupChild.program call.params call.data state.parent) world).run.1 = some finished →
      (∀ items, NativeBabyBearSingleOpening.checkedHelperItems (call.data.requests.val.map Request.repetitions)
        call.data.roots.val finished.inputs.helperClaims call.helpers = some items →
        ∀ item ∈ items, (NativeBabyBearSingleOpening.queryBytes item.root finished.inputs.helperQuery item.claim).length <
          TranscriptFrame.lengthLimit ∧
          (NativeBabyBearSingleOpening.responsesCodec.encode item.responses).length < TranscriptFrame.lengthLimit) ∧
      NativeBabyBearBatchTranscript.LookupClaimFramesFit finished.inputs.source.query call.data.sourceValues ∧
      (∀ next after,
        (run (NativeBabyBearBatchTranscript.collectSourceClaims { state with parent := next }
          (fun slot => ((call.registry.val[slot]?).map Source.parameters).getD call.helper)
          requests finished.inputs.source.query call.data.sourceValues) world).run.1 = some after →
        NativeBabyBearBatchTranscript.SourceFramesFit after.state call.openings)) :
    (call.stage helperRole role).ScalarCovered parent world := by
  refine ⟨scalar_registered_key_budget call.params call.helper call.registry call.data parent call.helperFuel
    call.sourceFuel call.helpers call.openings world framed prepareFits groupFits flatFits rootsFit statementFits
    roundFits terminalFits openingFits, ?_⟩
  intro returned accepted
  exact NativeTranscriptFraming.of_extension framed
    (verify_extends call.params call.helper call.registry call.data parent call.helperFuel call.sourceFuel
      call.helpers call.openings world prepareFits groupFits flatFits openingFits returned accepted)

open ClosedByteMachineBabyBearFieldWork (OpeningKeyBudget roleGeometry) in
theorem Invocation.stage_coverage_of_build (call : Invocation) (helperRole role : NativeBrakedownCalibration.Role)
    (parent : Transcript) (world : World)
    (framed : NativeTranscriptFraming.Framed parent) (prepareFits : PrepareFramesFit call.data call.registry)
    (groupFits : (NativeBabyBearLookupChild.grouped call.data.requests).length < TranscriptFrame.lengthLimit)
    (flatFits : (NativeBabyBearColumnAuthentication.rowCodec.encode
      ⟨NativeBabyBearLookupChild.multiplicities call.data.requests, call.data.flatFits⟩).length < TranscriptFrame.lengthLimit)
    (rootsFit : (NativeRootMessage.encode call.data.roots.val call.data.roots.property).length < TranscriptFrame.lengthLimit)
    (statementFits : ∀ state ready,
      (run (prepare call.params call.helper call.registry call.data call.helpers.length parent) world).run.1 = some state →
      (run (NativeBabyBearLookupPrelude.prepare call.params.dimension call.data.requests call.data.roots call.params.lookupFuel
        call.params.equalityFuel (NativeBabyBearLookupChild.forkedBytes call.data state.parent world)) world).run.1 = some ready →
      (NativeBabyBearScalarBatch.statementBytes ready.statement).length < TranscriptFrame.lengthLimit)
    (roundFits : ∀ index messages, NativeBabyBearScalarBatch.roundMessages index call.data.proof = some messages →
      (NativeBabyBearScalarBatch.roundBytes index messages).length < TranscriptFrame.lengthLimit)
    (terminalFits : (NativeBabyBearLookupChild.terminalBytes call.data.sourceValues call.data.helperValues).length <
      TranscriptFrame.lengthLimit)
    (helperBuilt : NativeBrakedownParameters.build NativeGoldBlockCode.description call.helper =
      some (roleGeometry helperRole))
    (helperWidth : call.helper.width.val = NativeBrakedownCalibration.testWidth .babyBear helperRole)
    (sourceBuilt : ∀ slot < call.registry.val.length,
      NativeBrakedownParameters.build NativeGoldBlockCode.description
        (((call.registry.val[slot]?).map Source.parameters).getD call.helper) = some (roleGeometry role))
    (openingFits : ∀ state requests finished,
      (run (prepare call.params call.helper call.registry call.data call.helpers.length parent) world).run.1 = some state →
      NativeBabyBearLookupChild.wireRequests call.data.requests = some requests →
      (run (NativeBabyBearLookupChild.program call.params call.data state.parent) world).run.1 = some finished →
      (∀ items, NativeBabyBearSingleOpening.checkedHelperItems (call.data.requests.val.map Request.repetitions)
        call.data.roots.val finished.inputs.helperClaims call.helpers = some items →
        ∀ item ∈ items, (NativeBabyBearSingleOpening.queryBytes item.root finished.inputs.helperQuery item.claim).length <
          TranscriptFrame.lengthLimit ∧
          (NativeBabyBearSingleOpening.responsesCodec.encode item.responses).length < TranscriptFrame.lengthLimit) ∧
      NativeBabyBearBatchTranscript.LookupClaimFramesFit finished.inputs.source.query call.data.sourceValues ∧
      (∀ next after,
        (run (NativeBabyBearBatchTranscript.collectSourceClaims { state with parent := next }
          (fun slot => ((call.registry.val[slot]?).map Source.parameters).getD call.helper)
          requests finished.inputs.source.query call.data.sourceValues) world).run.1 = some after →
        NativeBabyBearBatchTranscript.SourceFramesFit after.state call.openings)) :
    let stage := call.stage helperRole role
    OpeningKeyBudget parent.profile (stage.runFrom parent) world stage.fieldBudget ∧
      NativeBabyBearBatchIndexKey.KeyBudget (stage.runFrom parent) world stage.indexBudget ∧
      NativeBabyBearSingleIndexCut.ColumnKeyBudget (stage.runFrom parent) world stage.columnBudget ∧
      (∀ returned, (run (stage.runFrom parent) world).run.1 = some returned →
        NativeTranscriptExtension.Extends parent returned ∧
        NativeBabyBearBatchIndexKey.FieldBeforeIndex (run (stage.runFrom parent) world).run.2 ∧
        NativeBabyBearSingleIndexCut.FieldBeforeIndex parent.profile (run (stage.runFrom parent) world).run.2) := by
  refine ⟨verify_openingKeyBudget call.params call.helper call.registry helperRole role helperBuilt sourceBuilt
    call.data parent call.helperFuel call.sourceFuel call.helpers call.openings world framed
    prepareFits groupFits flatFits rootsFit statementFits roundFits terminalFits openingFits,
    verify_batchIndexKeyBudget_min call.params call.helper call.registry call.data parent call.helperFuel call.sourceFuel
      call.helpers call.openings world framed prepareFits groupFits flatFits rootsFit statementFits roundFits
      terminalFits openingFits,
    verify_columnKeyBudget call.params call.helper call.registry call.data parent call.helperFuel call.sourceFuel
      call.helpers call.openings world framed prepareFits groupFits flatFits rootsFit statementFits roundFits
      terminalFits openingFits, ?_⟩
  intro returned accepted
  exact ⟨verify_extends call.params call.helper call.registry call.data parent call.helperFuel call.sourceFuel
    call.helpers call.openings world prepareFits groupFits flatFits openingFits returned accepted,
    acceptedVerify_fieldBeforeIndex call.params call.helper call.registry call.data parent call.helperFuel call.sourceFuel
      call.helpers call.openings world framed prepareFits groupFits flatFits rootsFit statementFits roundFits
      terminalFits openingFits returned accepted,
    acceptedVerify_singleFieldBeforeIndex_of_build call.params call.helper call.registry call.data parent call.helperFuel call.sourceFuel
      call.helpers call.openings world framed prepareFits groupFits flatFits rootsFit statementFits roundFits
      terminalFits openingFits helperRole helperBuilt helperWidth returned accepted⟩

open ClosedByteMachineBabyBearFieldWork (OpeningKeyBudget roleGeometry) in
-- Preserve the named quota argument of the calibrated interface.
set_option linter.unusedVariables false in
theorem Invocation.stage_coverage (call : Invocation) (helperRole role : NativeBrakedownCalibration.Role)
    (parent : Transcript) (world : World)
    (framed : NativeTranscriptFraming.Framed parent) (prepareFits : PrepareFramesFit call.data call.registry)
    (groupFits : (NativeBabyBearLookupChild.grouped call.data.requests).length < TranscriptFrame.lengthLimit)
    (flatFits : (NativeBabyBearColumnAuthentication.rowCodec.encode
      ⟨NativeBabyBearLookupChild.multiplicities call.data.requests, call.data.flatFits⟩).length < TranscriptFrame.lengthLimit)
    (rootsFit : (NativeRootMessage.encode call.data.roots.val call.data.roots.property).length < TranscriptFrame.lengthLimit)
    (statementFits : ∀ state ready,
      (run (prepare call.params call.helper call.registry call.data call.helpers.length parent) world).run.1 = some state →
      (run (NativeBabyBearLookupPrelude.prepare call.params.dimension call.data.requests call.data.roots call.params.lookupFuel
        call.params.equalityFuel (NativeBabyBearLookupChild.forkedBytes call.data state.parent world)) world).run.1 = some ready →
      (NativeBabyBearScalarBatch.statementBytes ready.statement).length < TranscriptFrame.lengthLimit)
    (roundFits : ∀ index messages, NativeBabyBearScalarBatch.roundMessages index call.data.proof = some messages →
      (NativeBabyBearScalarBatch.roundBytes index messages).length < TranscriptFrame.lengthLimit)
    (terminalFits : (NativeBabyBearLookupChild.terminalBytes call.data.sourceValues call.data.helperValues).length <
      TranscriptFrame.lengthLimit)
    (helperBuilt : NativeBrakedownParameters.build NativeGoldBlockCode.description call.helper =
      some (roleGeometry helperRole))
    (helperWidth : call.helper.width.val = NativeBrakedownCalibration.testWidth .babyBear helperRole)
    (helperQuota : 544 ≤ call.helper.queries.val)
    (sourceBuilt : ∀ slot < call.registry.val.length,
      NativeBrakedownParameters.build NativeGoldBlockCode.description
        (((call.registry.val[slot]?).map Source.parameters).getD call.helper) = some (roleGeometry role))
    (openingFits : ∀ state requests finished,
      (run (prepare call.params call.helper call.registry call.data call.helpers.length parent) world).run.1 = some state →
      NativeBabyBearLookupChild.wireRequests call.data.requests = some requests →
      (run (NativeBabyBearLookupChild.program call.params call.data state.parent) world).run.1 = some finished →
      (∀ items, NativeBabyBearSingleOpening.checkedHelperItems (call.data.requests.val.map Request.repetitions)
        call.data.roots.val finished.inputs.helperClaims call.helpers = some items →
        ∀ item ∈ items, (NativeBabyBearSingleOpening.queryBytes item.root finished.inputs.helperQuery item.claim).length <
          TranscriptFrame.lengthLimit ∧
          (NativeBabyBearSingleOpening.responsesCodec.encode item.responses).length < TranscriptFrame.lengthLimit) ∧
      NativeBabyBearBatchTranscript.LookupClaimFramesFit finished.inputs.source.query call.data.sourceValues ∧
      (∀ next after,
        (run (NativeBabyBearBatchTranscript.collectSourceClaims { state with parent := next }
          (fun slot => ((call.registry.val[slot]?).map Source.parameters).getD call.helper)
          requests finished.inputs.source.query call.data.sourceValues) world).run.1 = some after →
        NativeBabyBearBatchTranscript.SourceFramesFit after.state call.openings)) :
    let stage := call.stage helperRole role
    OpeningKeyBudget parent.profile (stage.runFrom parent) world stage.fieldBudget ∧
      NativeBabyBearBatchIndexKey.KeyBudget (stage.runFrom parent) world stage.indexBudget ∧
      NativeBabyBearSingleIndexCut.ColumnKeyBudget (stage.runFrom parent) world stage.columnBudget ∧
      (∀ returned, (run (stage.runFrom parent) world).run.1 = some returned →
        NativeTranscriptExtension.Extends parent returned ∧
        NativeBabyBearBatchIndexKey.FieldBeforeIndex (run (stage.runFrom parent) world).run.2 ∧
        NativeBabyBearSingleIndexCut.FieldBeforeIndex parent.profile (run (stage.runFrom parent) world).run.2) :=
  Invocation.stage_coverage_of_build call helperRole role parent world framed prepareFits groupFits flatFits
    rootsFit statementFits roundFits terminalFits helperBuilt helperWidth sourceBuilt openingFits

def runVerifierStages (stages : List VerifierStage) (parent : Transcript) : Program (Option Transcript) :=
  match stages with
  | [] => .pure (some parent)
  | first :: remaining =>
    bind (first.runFrom parent) fun result => result.elim (.pure none) (runVerifierStages remaining)

theorem runVerifierStages_scalarCoverage (stages : List VerifierStage) (parent : Transcript) (world : World)
    (framed : NativeTranscriptFraming.Framed parent)
    (covered : ∀ stage ∈ stages, ∀ input, NativeTranscriptFraming.Framed input → stage.ScalarCovered input world) :
    ScalarKeyBudget (runVerifierStages stages parent) world (stages.map VerifierStage.scalarBudget).sum := by
  induction stages generalizing parent with
  | nil => exact ScalarKeyBudget.pure _ world
  | cons first remaining ih =>
    obtain ⟨budget, preserves⟩ := covered first List.mem_cons_self parent framed
    simp only [runVerifierStages, List.map_cons, List.sum_cons]
    apply ScalarKeyBudget.bind _ _ world _ _ budget
    cases visited : (run (first.runFrom parent) world).run.1 with
    | none => exact ScalarKeyBudget.weaken (ScalarKeyBudget.pure _ world) (Nat.zero_le _)
    | some next =>
      exact ih next (preserves next visited) (fun stage member => covered stage (List.mem_cons_of_mem _ member))

open ClosedByteMachineBabyBearFieldWork (OpeningKeyBudget) in
/-- A transcript-threaded verifier pays for each stage it reaches. On a
successful run, the individual ordering invariants cover the entire log. -/
theorem runVerifierStages_coverage (stages : List VerifierStage) (parent : Transcript) (world : World)
    (profile : Digest) (valid : Transcript → Prop) (validParent : valid parent)
    (covered : ∀ stage ∈ stages, ∀ input, valid input →
      OpeningKeyBudget profile (stage.runFrom input) world stage.fieldBudget ∧
      NativeBabyBearBatchIndexKey.KeyBudget (stage.runFrom input) world stage.indexBudget ∧
      (∀ returned, (run (stage.runFrom input) world).run.1 = some returned →
        valid returned ∧ NativeBabyBearBatchIndexKey.FieldBeforeIndex (run (stage.runFrom input) world).run.2)) :
    OpeningKeyBudget profile (runVerifierStages stages parent) world (stages.map VerifierStage.fieldBudget).sum ∧
    NativeBabyBearBatchIndexKey.KeyBudget (runVerifierStages stages parent) world
      (stages.map VerifierStage.indexBudget).sum ∧
    (∀ returned, (run (runVerifierStages stages parent) world).run.1 = some returned →
      valid returned ∧ NativeBabyBearBatchIndexKey.FieldBeforeIndex (run (runVerifierStages stages parent) world).run.2) := by
  induction stages generalizing parent with
  | nil =>
    refine ⟨OpeningKeyBudget.pure profile (some parent) world _,
      NativeBabyBearBatchIndexKey.KeyBudget.pure (some parent) world _,
      ?_⟩
    intro returned accepted
    change some parent = some returned at accepted
    cases Option.some.inj accepted
    exact ⟨validParent, NativeBabyBearBatchIndexKey.FieldBeforeIndex.of_noIndex [] (by simp)⟩
  | cons stage remaining ih =>
    obtain ⟨firstField, firstIndex, firstOrder⟩ := covered stage List.mem_cons_self parent validParent
    let tail := fun status : Option Transcript => status.elim (.pure none) (runVerifierStages remaining)
    have restFieldIndex :
        OpeningKeyBudget profile (tail (run (stage.runFrom parent) world).run.1) world
          (remaining.map VerifierStage.fieldBudget).sum ∧
        NativeBabyBearBatchIndexKey.KeyBudget (tail (run (stage.runFrom parent) world).run.1) world
          (remaining.map VerifierStage.indexBudget).sum := by
      cases result : (run (stage.runFrom parent) world).run.1 with
      | none =>
        exact ⟨OpeningKeyBudget.pure profile none world _, NativeBabyBearBatchIndexKey.KeyBudget.pure none world _⟩
      | some next =>
        obtain ⟨field, index, _⟩ := ih next (firstOrder next result).1 (fun later member => covered later (List.mem_cons_of_mem _ member))
        exact ⟨field, index⟩
    refine ⟨OpeningKeyBudget.bind profile world _ tail _ _ firstField restFieldIndex.1,
      NativeBabyBearBatchIndexKey.KeyBudget.bind _ tail world _ _ firstIndex restFieldIndex.2, ?_⟩
    intro returned accepted
    change (run (bind (stage.runFrom parent) tail) world).run.1 = some returned at accepted
    rw [OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
    cases result : (run (stage.runFrom parent) world).run.1 with
    | none => rw [result] at accepted; contradiction
    | some next =>
      have tailOrder := (ih next (firstOrder next result).1 (fun later member => covered later (List.mem_cons_of_mem _ member))).2.2
      rw [result] at accepted
      obtain ⟨validReturned, orderedTail⟩ := tailOrder returned accepted
      refine ⟨validReturned, ?_⟩
      apply NativeBabyBearBatchIndexKey.fieldBeforeIndex_bind _ tail world (firstOrder next result).2
      rw [result]
      exact orderedTail


open NativeBabyBearSingleIndexCut (ColumnKeyBudget FieldBeforeIndex fieldBeforeIndex_bind) in
/-- Compose the single-opening budget on every path and the ordering
witness along the accepted transcript path. -/
theorem runVerifierStages_singleCoverage (stages : List VerifierStage) (parent : Transcript) (world : World)
    (profile : Digest) (valid : Transcript → Prop) (validParent : valid parent)
    (covered : ∀ stage ∈ stages, ∀ input, valid input →
      ColumnKeyBudget (stage.runFrom input) world stage.columnBudget ∧
      (∀ returned, (run (stage.runFrom input) world).run.1 = some returned →
        valid returned ∧ FieldBeforeIndex profile (run (stage.runFrom input) world).run.2)) :
    ColumnKeyBudget (runVerifierStages stages parent) world (stages.map VerifierStage.columnBudget).sum ∧
    (∀ returned, (run (runVerifierStages stages parent) world).run.1 = some returned →
      FieldBeforeIndex profile (run (runVerifierStages stages parent) world).run.2) := by
  induction stages generalizing parent with
  | nil =>
    exact ⟨ColumnKeyBudget.pure (some parent) world _, fun _ _ => FieldBeforeIndex.of_noIndex profile [] (by simp)⟩
  | cons stage remaining ih =>
    obtain ⟨firstBudget, firstOrder⟩ := covered stage List.mem_cons_self parent validParent
    let tail := fun status : Option Transcript => status.elim (.pure none) (runVerifierStages remaining)
    have tailBudget : ColumnKeyBudget (tail (run (stage.runFrom parent) world).run.1) world
        (remaining.map VerifierStage.columnBudget).sum := by
      cases result : (run (stage.runFrom parent) world).run.1 with
      | none => exact ColumnKeyBudget.pure none world _
      | some next =>
        exact (ih next (firstOrder next result).1
          (fun later member => covered later (List.mem_cons_of_mem _ member))).1
    refine ⟨ColumnKeyBudget.bind _ tail world _ _ firstBudget tailBudget, ?_⟩
    intro returned accepted
    change (run (bind (stage.runFrom parent) tail) world).run.1 = some returned at accepted
    rw [OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
    cases result : (run (stage.runFrom parent) world).run.1 with
    | none => rw [result] at accepted; contradiction
    | some next =>
      rw [result] at accepted
      have tailOrder := (ih next (firstOrder next result).1
        (fun later member => covered later (List.mem_cons_of_mem _ member))).2
      apply fieldBeforeIndex_bind profile _ tail world (firstOrder next result).2
      rw [result]
      exact tailOrder returned accepted

open MeasureTheory ProbabilityTheory in
open ClosedByteMachine (Instruction State Tape take initialise) in
open InputIndexedOracle (law) in
open NativeBabyBearSingleIndexCut (ColumnKeyBudget FieldBeforeIndex sparseRoleEvent128 nearbyColumnBits) in
/-- The registered stage budgets pay for nearby native-quota column events
anywhere in an adaptive verifier schedule. -/
theorem runVerifierStages_sparse_role_128_le_work (code : List Instruction) (publicData : Input)
    (privateData : Tape → Input) (fuel : ℕ) (stages : List VerifierStage) (parent : State → Transcript)
    (profile dummy : Digest) (role : NativeBrakedownCalibration.Role) (valid : Transcript → Prop)
    (validParent : ∀ s, valid (parent s))
    (covered : ∀ world stage, stage ∈ stages → ∀ input, valid input →
      ColumnKeyBudget (stage.runFrom input) world stage.columnBudget ∧
      (∀ returned, (run (stage.runFrom input) world).run.1 = some returned →
        valid returned ∧ FieldBeforeIndex profile (run (stage.runFrom input) world).run.2)) :
    let attacker := take code publicData fuel (initialise code privateData)
    let verify := fun s => runVerifierStages stages (parent s)
    law {world | ∃ position, sparseRoleEvent128 (bind attacker verify) profile dummy role position world} ≤
      (1 / (2 : ENNReal)^nearbyColumnBits role) *
        (ClosedByteMachineWork.expectedWork code publicData privateData + (stages.map VerifierStage.columnBudget).sum) := by
  classical
  intro attacker verify
  have cover world := (runVerifierStages_singleCoverage stages (parent (run attacker world).run.1) world
    profile valid (validParent _) (covered world)).1
  exact NativeBabyBearSingleIndexCut.sparse_role_lifetime_128_le_work code publicData privateData fuel verify
    profile dummy role _ (fun world => Classical.choose (cover world))
    (fun world => (Classical.choose_spec (cover world)).1) (fun world => (Classical.choose_spec (cover world)).2)

/-- An accepting full trace contains the actual accepted run of each
scheduled stage, at the transcript that stage received. -/
theorem runVerifierStages_stageLog (stages : List VerifierStage) (parent : Transcript) (world : World)
    (returned : Transcript) (accepted : (run (runVerifierStages stages parent) world).run.1 = some returned)
    (index : Fin stages.length) :
    ∃ input output,
      (run (runVerifierStages (stages.take index.val) parent) world).run.1 = some input ∧
      (run ((stages.get index).runFrom input) world).run.1 = some output ∧
      (run ((stages.get index).runFrom input) world).run.2.Sublist
        (run (runVerifierStages stages parent) world).run.2 := by
  induction stages generalizing parent with
  | nil => exact Fin.elim0 index
  | cons stage remaining ih =>
    let tail := fun status : Option Transcript => status.elim (.pure none) (runVerifierStages remaining)
    change (run (bind (stage.runFrom parent) tail) world).run.1 = some returned at accepted
    rw [OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
    cases result : (run (stage.runFrom parent) world).run.1 with
    | none => rw [result] at accepted; contradiction
    | some next =>
      rw [result] at accepted
      have logs : (run (runVerifierStages (stage :: remaining) parent) world).run.2 =
          (run (stage.runFrom parent) world).run.2 ++ (run (runVerifierStages remaining next) world).run.2 := by
        change (run (bind (stage.runFrom parent) tail) world).run.2 = _
        rw [OracleProgram.run_bind, ObservationReplay.run_bind, result]
        rfl
      refine Fin.cases ?_ (fun later => ?_) index
      · exact ⟨parent, next, rfl, result, by rw [logs]; exact List.sublist_append_left _ _⟩
      · obtain ⟨input, output, prefixAccepted, opened, subtrace⟩ := ih next accepted later
        refine ⟨input, output, ?_, opened, by rw [logs]; exact subtrace.trans (List.sublist_append_right _ _)⟩
        change (run (bind (stage.runFrom parent) (fun status =>
          status.elim (.pure none) (runVerifierStages (remaining.take later.val)))) world).run.1 = some input
        rw [OracleProgram.run_bind, ObservationReplay.run_bind, result]
        exact prefixAccepted


section

local instance : DecidableEq Digest := NativeGoldColumnAuthentication.digestDecidableEq

/-- A mismatch in an indexed registered stage is charged in the ambient
trace that contains the entire accepting schedule. -/
theorem Invocation.stage_source_failure {A : Type} (program : Program A) (call : Invocation)
    (helperRole role : NativeBrakedownCalibration.Role) (sourceRole : role = .source ∨ role = .finalSource)
    (dummy : Digest)
    (parent : Transcript) (world : World)
    (framed : NativeTranscriptFraming.Framed parent) (prepareFits : PrepareFramesFit call.data call.registry)
    (groupFits : (NativeBabyBearLookupChild.grouped call.data.requests).length < TranscriptFrame.lengthLimit)
    (flatFits : (NativeBabyBearColumnAuthentication.rowCodec.encode
      ⟨NativeBabyBearLookupChild.multiplicities call.data.requests, call.data.flatFits⟩).length < TranscriptFrame.lengthLimit)
    (openingFits : ∀ state requests finished,
      (run (prepare call.params call.helper call.registry call.data call.helpers.length parent) world).run.1 = some state →
      NativeBabyBearLookupChild.wireRequests call.data.requests = some requests →
      (run (NativeBabyBearLookupChild.program call.params call.data state.parent) world).run.1 = some finished →
      (∀ items, NativeBabyBearSingleOpening.checkedHelperItems (call.data.requests.val.map Request.repetitions)
        call.data.roots.val finished.inputs.helperClaims call.helpers = some items →
        ∀ item ∈ items, (NativeBabyBearSingleOpening.queryBytes item.root finished.inputs.helperQuery item.claim).length <
          TranscriptFrame.lengthLimit ∧
          (NativeBabyBearSingleOpening.responsesCodec.encode item.responses).length < TranscriptFrame.lengthLimit) ∧
      NativeBabyBearBatchTranscript.LookupClaimFramesFit finished.inputs.source.query call.data.sourceValues ∧
      (∀ next after,
        (run (NativeBabyBearBatchTranscript.collectSourceClaims { state with parent := next }
          (fun slot => ((call.registry.val[slot]?).map Source.parameters).getD call.helper)
          requests finished.inputs.source.query call.data.sourceValues) world).run.1 = some after →
        NativeBabyBearBatchTranscript.SourceFramesFit after.state call.openings))
    (stages : List VerifierStage) (start : Transcript) (index : Fin stages.length)
    (scheduled : stages.get index = call.stage helperRole role)
    (prefixAccepted : (run (runVerifierStages (stages.take index.val) start) world).run.1 = some parent)
    (returned : Transcript)
    (accepted : (run (runVerifierStages stages start) world).run.1 = some returned)
    (included : (run (runVerifierStages stages start) world).run.2.Sublist (run program world).run.2)
    (padding : call.params.sourcePadding = 2)
    (dimensions : call.params.sourceVariables = left .babyBear role + (roleVariables .babyBear role - left .babyBear role))
    (calibrated : ∀ slot < call.registry.val.length,
      SourceBatchCalibration role (((call.registry.val[slot]?).map Source.parameters).getD call.helper))
    (mismatch : TerminalSourceMismatch program world call.params call.helper call.registry call.data parent
      call.helpers.length role sourceRole dummy)
    (safe : CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2) :
    SourceOpeningFailure program world parent.profile dummy role := by
  obtain ⟨input, output, prefixRun, opened, trace⟩ :=
    runVerifierStages_stageLog stages start world returned accepted index
  have same := Option.some.inj (prefixRun.symm.trans prefixAccepted)
  subst input
  rw [scheduled] at opened trace
  exact acceptedVerify_source_failure program call.params call.helper call.registry role sourceRole dummy call.data
    parent call.helperFuel call.sourceFuel call.helpers call.openings world framed prepareFits groupFits flatFits
    openingFits output opened (trace.trans included) padding dimensions calibrated mismatch safe

end

open NativeBrakedownCalibration (message)
open NativeExtensionFields (BabyBear6)

/-- An indexed helper mismatch uses the advertised value and the scalar
terminal actually executed from this stage's input transcript. -/
def Invocation.terminalHelperMismatch {A : Type} (program : Program A) (world : World) (call : Invocation)
    (parent : Transcript) (helperRole : NativeBrakedownCalibration.Role)
    (isHelper : helperRole = .helper ∨ helperRole = .finalHelper) (dummy : Digest) : Prop :=
  ∃ state ready terminal,
    (run (prepare call.params call.helper call.registry call.data call.helpers.length parent) world).run.1 = some state ∧
    (run (NativeBabyBearLookupPrelude.prepare call.params.dimension call.data.requests call.data.roots call.params.lookupFuel
      call.params.equalityFuel (NativeBabyBearLookupChild.forkedBytes call.data state.parent world)) world).run.1 = some ready ∧
    (run (NativeBabyBearScalarBatch.verify ready.statement call.data.proof call.params.scalarFuel ready.transcript)
      world).run.1 = some terminal ∧
    ∃ point : Fin (left .babyBear helperRole + (roleVariables .babyBear helperRole - left .babyBear helperRole)) → BabyBear6,
      terminal.point = List.ofFn point ∧
      ∃ (ordinal : ℕ) (root : Digest) (advertised : NativeFieldWire.BabyExtension)
        (raw : NativeBabyBearSingleOpening.Responses) (columns : List NativeBabyBearColumnAuthentication.Column),
        call.data.roots.val[ordinal]? = some root ∧ call.data.helperValues.val[ordinal]? = some advertised ∧
        call.helpers[ordinal]? = some (raw, columns) ∧
        NativeBabyBearLookupTerminal.HelperReferenceMismatch program world helperRole isHelper dummy root point
          (NativeFieldWire.babyExtensionValue advertised)

open NativeExtensionFields (BabyBear6) in
open NativeBabyBearLookupPolynomial (Tables truth truth_of_terminal_reference) in
set_option maxHeartbeats 1000000 in
/-- Absence of the two priced terminal mismatches gives the honest pair
of claims for an actual scalar job using the final reconstructed words. -/
theorem Invocation.job_truth_of_no_terminal_mismatch {A : Type} (program : Program A)
    (world : World) (call : Invocation) (parent : Transcript)
    (sourceRole helperRole : NativeBrakedownCalibration.Role)
    (isSource : sourceRole = .source ∨ sourceRole = .finalSource)
    (isHelper : helperRole = .helper ∨ helperRole = .finalHelper) (dummy : Digest)
    (sourceSize : 3 + (left .babyBear sourceRole + (roleVariables .babyBear sourceRole - left .babyBear sourceRole)) =
      call.params.dimension.val)
    (helperSize : left .babyBear helperRole + (roleVariables .babyBear helperRole - left .babyBear helperRole) =
      call.params.dimension.val)
    (state : NativeDeferredOpeningBatch.State) (ready : NativeBabyBearLookupPrelude.Ready)
    (terminal : NativeBabyBearScalarBatch.Terminal)
    (inputs : NativeBabyBearLookupProjection.OpeningInputs (6 + call.params.sourcePadding))
    (prepared : (run (prepare call.params call.helper call.registry call.data call.helpers.length parent) world).run.1 = some state)
    (sampled : (run (NativeBabyBearLookupPrelude.prepare call.params.dimension call.data.requests call.data.roots
      call.params.lookupFuel call.params.equalityFuel (NativeBabyBearLookupChild.forkedBytes call.data state.parent world))
      world).run.1 = some ready)
    (scalar : (run (NativeBabyBearScalarBatch.verify ready.statement call.data.proof call.params.scalarFuel
      ready.transcript) world).run.1 = some terminal)
    (guarded : NativeBabyBearLookupTerminal.guardOpeningInputs call.params.helperPadding call.params.sourcePadding
      call.params.sourceVariables call.params.helperFits call.params.sourceFits ready.jobs call.data.helperValues.val
      call.data.sourceValues.val terminal = some inputs)
    (sourceGood : ¬TerminalSourceMismatch program world call.params call.helper call.registry call.data parent
      call.helpers.length sourceRole isSource dummy)
    (helperGood : ¬call.terminalHelperMismatch program world parent helperRole isHelper dummy)
    (point : Fin call.params.dimension.val → BabyBear6) (pointEq : terminal.point = List.ofFn point)
    (ordinal : ℕ) (job : NativeBabyBearLookupTerminal.Job) (atJob : ready.jobs[ordinal]? = some job)
    (root : Digest) (atRoot : call.data.roots.val[ordinal]? = some root)
    (advertised : NativeFieldWire.BabyExtension) (atHelper : call.data.helperValues.val[ordinal]? = some advertised)
    (sum identity : BabyBear6) (atSum : terminal.expected[2 * ordinal]? = some sum)
    (atIdentity : terminal.expected[2 * ordinal + 1]? = some identity)
    (equalityPoint : Fin call.params.dimension.val → BabyBear6) (compression : BabyBear6)
    (equality : job.equalityPoint = List.ofFn equalityPoint)
    (weights : job.powers = List.ofFn (fun i : Fin job.sourceSlots.length => compression ^ i.val))
    (shift : call.params.dimension.val < 64) :
    [sum, identity] = truth [Tables.ofCommitments job equalityPoint compression sourceRole helperRole isSource isHelper
      sourceSize helperSize state dummy root (sourceReferenceLog program world dummy)] terminal.point := by
  have castList {m n : ℕ} (size : m = n) (p : Fin n → BabyBear6) :
      List.ofFn (fun i => p (Fin.cast size i)) = List.ofFn p := by
    cases size
    rfl
  let sourcePoint := fun i => point (Fin.cast sourceSize i)
  let helperPoint := fun i => point (Fin.cast helperSize i)
  have sourcePointEq : terminal.point = List.ofFn sourcePoint := pointEq.trans (castList sourceSize point).symm
  have helperPointEq : terminal.point = List.ofFn helperPoint := pointEq.trans (castList helperSize point).symm
  let helper := NativeFieldWire.babyExtensionValue advertised
  have atValue : (call.data.helperValues.val.map NativeFieldWire.babyExtensionValue)[ordinal]? = some helper := by
    rw [List.getElem?_map, atHelper]
    rfl
  let log := sourceReferenceLog program world dummy
  have sourceMatch : terminalValue (List.ofFn sourcePoint) job (job.sourceSlots.map
      (registrySourceValue sourceRole isSource dummy log sourcePoint state)) helper = some identity := by
    by_contra wrong
    exact sourceGood ⟨sourcePoint, state, ready, terminal, prepared, sampled, scalar, sourcePointEq,
      ordinal, job, helper, identity, atJob, atValue, atIdentity, wrong⟩
  have packetInside : ordinal < call.helpers.length := by
    have shape := (prepare_checked call.params call.helper call.registry call.data call.helpers.length
      parent world state prepared).2.1
    unfold proofShape at shape
    simp only [Bool.and_eq_true, decide_eq_true_eq] at shape
    have lengths : call.helpers.length = call.data.helperValues.val.length := by
      have hs : call.helpers.length = (call.data.requests.val.map Request.repetitions).sum := by tauto
      have vs : call.data.helperValues.val.length = (call.data.requests.val.map Request.repetitions).sum := by tauto
      exact hs.trans vs.symm
    rw [lengths]
    exact (List.getElem?_eq_some_iff.mp atHelper).1
  let packet := call.helpers[ordinal]'packetInside
  have atPacket : call.helpers[ordinal]? = some (packet.1, packet.2) := by
    rw [List.getElem?_eq_getElem packetInside]
  have helperMatch : helper = ExtensionQuery.evaluate _ helperPoint
      (NativeBabyBearLookupTerminal.helperReferenceTable helperRole isHelper dummy root log) := by
    by_contra wrong
    exact helperGood ⟨state, ready, terminal, prepared, sampled, scalar, helperPoint, helperPointEq,
      ordinal, root, advertised, packet.1, packet.2, atRoot, atHelper, atPacket, wrong⟩
  have checked := (NativeBabyBearLookupTerminal.guardOpeningInputs_checked _ _ _ _ _ ready.jobs
    call.data.helperValues.val call.data.sourceValues.val terminal inputs guarded).1
  have jobChecked := NativeBabyBearLookupTerminal.checkJobs_at _ _ _ _ _ _ _ checked ordinal job
    helper sum identity atJob atValue atSum atIdentity
  have sumEq := (NativeBabyBearLookupTerminal.checkJob_sound _ _ _ _ _ _ _ _ jobChecked).1
  obtain ⟨fits, registered⟩ := acceptedPrepare_job_geometry call.params call.helper call.registry
    call.data call.helpers.length parent world state ready prepared sampled job (List.mem_of_getElem? atJob)
  let table := Tables.ofCommitments job equalityPoint compression sourceRole helperRole isSource isHelper
    sourceSize helperSize state dummy root log
  have sourceValues := Tables.ofCommitments_source_eval job point equalityPoint compression sourceRole helperRole
    isSource isHelper sourceSize helperSize state dummy root log registered
  have tableHelper : helper = ExtensionQuery.evaluate call.params.dimension.val point table.helper :=
    helperMatch.trans (NativeBabyBearLookupPolynomial.evaluate_cast helperSize point _).symm
  rw [pointEq]
  refine truth_of_terminal_reference point table job helper sum identity rfl equality rfl weights tableHelper
    fits shift sumEq ?_
  rw [sourceValues, ← castList sourceSize point]
  exact sourceMatch

open NativeExtensionFields (BabyBear6) in
open NativeBabyBearLookupPolynomial (Tables truth truth_of_indexed_pairs) in
set_option maxHeartbeats 1000000 in
/-- The actual scalar terminal equals the honest batch on the ordered
commitment tables outside both terminal mismatch events. -/
theorem Invocation.terminal_truth_of_no_terminal_mismatch {A : Type} (program : Program A)
    (world : World) (call : Invocation) (parent : Transcript)
    (sourceRole helperRole : NativeBrakedownCalibration.Role)
    (isSource : sourceRole = .source ∨ sourceRole = .finalSource)
    (isHelper : helperRole = .helper ∨ helperRole = .finalHelper) (dummy : Digest)
    (sourceSize : 3 + (left .babyBear sourceRole + (roleVariables .babyBear sourceRole - left .babyBear sourceRole)) =
      call.params.dimension.val)
    (helperSize : left .babyBear helperRole + (roleVariables .babyBear helperRole - left .babyBear helperRole) =
      call.params.dimension.val)
    (state : NativeDeferredOpeningBatch.State) (ready : NativeBabyBearLookupPrelude.Ready)
    (terminal : NativeBabyBearScalarBatch.Terminal)
    (inputs : NativeBabyBearLookupProjection.OpeningInputs (6 + call.params.sourcePadding))
    (prepared : (run (prepare call.params call.helper call.registry call.data call.helpers.length parent) world).run.1 = some state)
    (sampled : (run (NativeBabyBearLookupPrelude.prepare call.params.dimension call.data.requests call.data.roots
      call.params.lookupFuel call.params.equalityFuel (NativeBabyBearLookupChild.forkedBytes call.data state.parent world))
      world).run.1 = some ready)
    (scalar : (run (NativeBabyBearScalarBatch.verify ready.statement call.data.proof call.params.scalarFuel
      ready.transcript) world).run.1 = some terminal)
    (guarded : NativeBabyBearLookupTerminal.guardOpeningInputs call.params.helperPadding call.params.sourcePadding
      call.params.sourceVariables call.params.helperFits call.params.sourceFits ready.jobs call.data.helperValues.val
      call.data.sourceValues.val terminal = some inputs)
    (sourceGood : ¬TerminalSourceMismatch program world call.params call.helper call.registry call.data parent
      call.helpers.length sourceRole isSource dummy)
    (helperGood : ¬call.terminalHelperMismatch program world parent helperRole isHelper dummy)
    (point : Fin call.params.dimension.val → BabyBear6) (pointEq : terminal.point = List.ofFn point)
    (tables : List (Tables call.params.dimension.val))
    (tableCount : tables.length = ready.jobs.length)
    (tableModel : ∀ (index : ℕ) table job root, tables[index]? = some table → ready.jobs[index]? = some job →
      call.data.roots.val[index]? = some root →
      ∃ (equalityPoint : Fin call.params.dimension.val → BabyBear6) (compression : BabyBear6),
        job.equalityPoint = List.ofFn equalityPoint ∧
        job.powers = List.ofFn (fun i : Fin job.sourceSlots.length => compression ^ i.val) ∧
        table = Tables.ofCommitments job equalityPoint compression sourceRole helperRole isSource isHelper
          sourceSize helperSize state dummy root (sourceReferenceLog program world dummy))
    (shift : call.params.dimension.val < 64) :
    terminal.expected = truth tables terminal.point := by
  have checked := (NativeBabyBearLookupTerminal.guardOpeningInputs_checked _ _ _ _ _ ready.jobs
    call.data.helperValues.val call.data.sourceValues.val terminal inputs guarded).1
  obtain ⟨helpersCount, claimsCount⟩ := NativeBabyBearLookupTerminal.checkJobs_count _ _ _ _ _ _ _ checked
  rw [List.length_map] at helpersCount
  have shape := (prepare_checked call.params call.helper call.registry call.data call.helpers.length
    parent world state prepared).2.1
  unfold proofShape at shape
  simp only [Bool.and_eq_true, decide_eq_true_eq] at shape
  have rootCount : call.data.roots.val.length = call.data.helperValues.val.length := by
    have roots : call.data.roots.val.length = (call.data.requests.val.map Request.repetitions).sum := by tauto
    have helpers : call.data.helperValues.val.length = (call.data.requests.val.map Request.repetitions).sum := by tauto
    exact roots.trans helpers.symm
  apply truth_of_indexed_pairs tables terminal.point terminal.expected (claimsCount.trans (congrArg (2 * ·) tableCount.symm))
  intro index table sum identity atTable atSum atIdentity
  have inside : index < ready.jobs.length := tableCount ▸ (List.getElem?_eq_some_iff.mp atTable).1
  have inHelpers : index < call.data.helperValues.val.length := helpersCount ▸ inside
  have inRoots : index < call.data.roots.val.length := rootCount.symm ▸ inHelpers
  let job := ready.jobs[index]'inside
  let root := call.data.roots.val[index]'inRoots
  let helper := call.data.helperValues.val[index]'inHelpers
  have atJob : ready.jobs[index]? = some job := List.getElem?_eq_getElem inside
  have atRoot : call.data.roots.val[index]? = some root := List.getElem?_eq_getElem inRoots
  have atHelper : call.data.helperValues.val[index]? = some helper := List.getElem?_eq_getElem inHelpers
  obtain ⟨equalityPoint, compression, equality, weights, rfl⟩ := tableModel index table job root atTable atJob atRoot
  exact call.job_truth_of_no_terminal_mismatch program world parent sourceRole helperRole isSource isHelper dummy
    sourceSize helperSize state ready terminal inputs prepared sampled scalar guarded sourceGood helperGood
    point pointEq index job atJob root atRoot helper atHelper sum identity atSum atIdentity equalityPoint compression
    equality weights shift

open NativeExtensionFields (BabyBear6) in
open NativeBabyBearLookupPolynomial (Tables truth degrees native_powers_eq commitmentTables) in
set_option maxHeartbeats 1200000 in
/-- The accepted prelude and the indexed helper roots determine an ordered
table for every job. Outside the terminal mismatch events these tables
supply the scalar verifier's public degrees and honest terminal claims. -/
theorem Invocation.commitment_batch_of_no_terminal_mismatch {A : Type} (program : Program A)
    (world : World) (call : Invocation) (parent : Transcript)
    (sourceRole helperRole : NativeBrakedownCalibration.Role)
    (isSource : sourceRole = .source ∨ sourceRole = .finalSource)
    (isHelper : helperRole = .helper ∨ helperRole = .finalHelper) (dummy : Digest)
    (sourceSize : 3 + (left .babyBear sourceRole + (roleVariables .babyBear sourceRole - left .babyBear sourceRole)) =
      call.params.dimension.val)
    (helperSize : left .babyBear helperRole + (roleVariables .babyBear helperRole - left .babyBear helperRole) =
      call.params.dimension.val)
    (state : NativeDeferredOpeningBatch.State) (ready : NativeBabyBearLookupPrelude.Ready)
    (terminal : NativeBabyBearScalarBatch.Terminal)
    (inputs : NativeBabyBearLookupProjection.OpeningInputs (6 + call.params.sourcePadding))
    (prepared : (run (prepare call.params call.helper call.registry call.data call.helpers.length parent) world).run.1 = some state)
    (sampled : (run (NativeBabyBearLookupPrelude.prepare call.params.dimension call.data.requests call.data.roots
      call.params.lookupFuel call.params.equalityFuel (NativeBabyBearLookupChild.forkedBytes call.data state.parent world))
      world).run.1 = some ready)
    (scalar : (run (NativeBabyBearScalarBatch.verify ready.statement call.data.proof call.params.scalarFuel
      ready.transcript) world).run.1 = some terminal)
    (guarded : NativeBabyBearLookupTerminal.guardOpeningInputs call.params.helperPadding call.params.sourcePadding
      call.params.sourceVariables call.params.helperFits call.params.sourceFits ready.jobs call.data.helperValues.val
      call.data.sourceValues.val terminal = some inputs)
    (sourceGood : ¬TerminalSourceMismatch program world call.params call.helper call.registry call.data parent
      call.helpers.length sourceRole isSource dummy)
    (helperGood : ¬call.terminalHelperMismatch program world parent helperRole isHelper dummy)
    (point : Fin call.params.dimension.val → BabyBear6) (pointEq : terminal.point = List.ofFn point)
    (shift : call.params.dimension.val < 64) :
    let machine := (NativeLookupBatch.execute NativeExtensionFields.babyBearBasis 31 call.params.lookupFuel
      (NativeLookupBatch.initial (NativeBabyBearLookupPrelude.schedule call.data.requests)
        (NativeBabyBearLookupChild.forkedBytes call.data state.parent world)) world).1
    ∃ next, machine.control = .finished next ∧
      let equalities := (run (NativeLookupEquality.request NativeExtensionFields.babyBearBasis 31 call.params.dimension.val
        call.params.equalityFuel next call.data.roots.val call.data.roots.property) world).run.1.draws.map
          (fun draw => draw.coefficients.values)
      let tables := commitmentTables call.params.dimension ready.jobs call.data.roots.val
        (machine.completed.map fun entry => entry.selection.draws.map fun draw => draw.coefficients.values) equalities
        sourceRole helperRole isSource isHelper sourceSize helperSize state dummy (sourceReferenceLog program world dummy)
      (∀ first, ready.statement.infos.val.head? = some first → first.numVariables.val = call.params.dimension.val) ∧
      (ready.statement.infos.val.map fun info => info.maxMultiplicands.val) = degrees tables ∧
      terminal.expected = truth tables terminal.point := by
  have checked := (NativeBabyBearLookupTerminal.guardOpeningInputs_checked _ _ _ _ _ ready.jobs
    call.data.helperValues.val call.data.sourceValues.val terminal inputs guarded).1
  have helpersCount := (NativeBabyBearLookupTerminal.checkJobs_count _ _ _ _ _ _ _ checked).1
  rw [List.length_map] at helpersCount
  have shape := (prepare_checked call.params call.helper call.registry call.data call.helpers.length
    parent world state prepared).2.1
  unfold proofShape at shape
  simp only [Bool.and_eq_true, decide_eq_true_eq] at shape
  have rootsCount : call.data.roots.val.length = ready.jobs.length := by
    have roots : call.data.roots.val.length = (call.data.requests.val.map Request.repetitions).sum := by tauto
    have helpers : call.data.helperValues.val.length = (call.data.requests.val.map Request.repetitions).sum := by tauto
    exact roots.trans (helpersCount.trans helpers).symm
  let child := NativeBabyBearLookupChild.forkedBytes call.data state.parent world
  let machine := (NativeLookupBatch.execute NativeExtensionFields.babyBearBasis 31 call.params.lookupFuel
    (NativeLookupBatch.initial (NativeBabyBearLookupPrelude.schedule call.data.requests) child) world).1
  obtain ⟨next, done, _, _⟩ := NativeBabyBearLookupPrelude.prepare_origin call.params.dimension call.data.requests
    call.data.roots call.params.lookupFuel call.params.equalityFuel child world ready sampled
  rw [NativeLookupBatch.run_steps] at done
  let groups := machine.completed.map fun entry => entry.selection.draws.map fun draw => draw.coefficients.values
  let equalities := (run (NativeLookupEquality.request NativeExtensionFields.babyBearBasis 31 call.params.dimension.val
    call.params.equalityFuel next call.data.roots.val call.data.roots.property) world).run.1.draws.map
      (fun draw => draw.coefficients.values)
  let job (i : Fin ready.jobs.length) := ready.jobs.get i
  let root (i : Fin ready.jobs.length) := call.data.roots.val[i.val]'(rootsCount.symm ▸ i.isLt)
  have paramsAt (i : Fin ready.jobs.length) :
      ∃ (equalityPoint : Fin call.params.dimension.val → BabyBear6) (compression : BabyBear6),
        NativeBabyBearLookupPrelude.parametersAt call.params.dimension groups equalities i.val =
          some (equalityPoint, compression) ∧
        (job i).equalityPoint = List.ofFn equalityPoint ∧
        (job i).powers = NativeLookupChallenge.powers compression (job i).sourceSlots.length := by
    obtain ⟨actual, finished, equalityPoint, compression, read, equality, powers⟩ :=
      NativeBabyBearLookupPrelude.prepare_job_parameters_at call.params.dimension call.data.requests call.data.roots
        call.params.lookupFuel call.params.equalityFuel child world ready sampled i.val (job i)
        (List.getElem?_eq_getElem i.isLt)
    have same := NativeLookupBatch.Control.finished.inj (finished.symm.trans done)
    subst actual
    exact ⟨equalityPoint, compression, read, equality, powers⟩
  choose equalityPoint compression decoded equality weights using paramsAt
  let table (i : Fin ready.jobs.length) := Tables.ofCommitments (job i) (equalityPoint i) (compression i)
    sourceRole helperRole isSource isHelper sourceSize helperSize state dummy (root i) (sourceReferenceLog program world dummy)
  let tables := List.ofFn table
  have family : commitmentTables call.params.dimension ready.jobs call.data.roots.val groups equalities
      sourceRole helperRole isSource isHelper sourceSize helperSize state dummy (sourceReferenceLog program world dummy) = tables := by
    unfold commitmentTables tables
    apply congrArg List.ofFn
    funext i
    have rootAt : call.data.roots.val[i.val]? = some (root i) := List.getElem?_eq_getElem (rootsCount.symm ▸ i.isLt)
    simp only [decoded i, rootAt, Option.getD_some, table, job]
  have tableCount : tables.length = ready.jobs.length := List.length_ofFn
  have infoLayout := NativeBabyBearLookupPrelude.prepare_info_layout call.params.dimension call.data.requests call.data.roots
    call.params.lookupFuel call.params.equalityFuel (NativeBabyBearLookupChild.forkedBytes call.data state.parent world)
    world ready sampled
  refine ⟨next, done, ?_⟩
  change (∀ first, ready.statement.infos.val.head? = some first → first.numVariables.val = call.params.dimension.val) ∧
      (ready.statement.infos.val.map fun info => info.maxMultiplicands.val) =
        degrees (commitmentTables call.params.dimension ready.jobs call.data.roots.val groups equalities
          sourceRole helperRole isSource isHelper sourceSize helperSize state dummy (sourceReferenceLog program world dummy)) ∧
      terminal.expected = truth (commitmentTables call.params.dimension ready.jobs call.data.roots.val groups equalities
          sourceRole helperRole isSource isHelper sourceSize helperSize state dummy (sourceReferenceLog program world dummy))
        terminal.point
  rw [family]
  refine ⟨?_, ?_, ?_⟩
  · intro first selected
    obtain ⟨item, _, member⟩ := List.mem_flatMap.mp (infoLayout ▸ List.mem_of_head? selected)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> rfl
  · have sizes : tables.map Tables.logicalLength = ready.jobs.map NativeBabyBearLookupTerminal.Job.logicalLength := by
      unfold tables
      conv_rhs => rw [← List.ofFn_get ready.jobs]
      simp only [List.map_ofFn]
      rfl
    rw [infoLayout, List.map_flatMap]
    let pair (length : Usize) := [1, if length.val = 2 ^ call.params.dimension.val then 3 else 4]
    have leftSide : ready.jobs.flatMap (fun job =>
        ([⟨⟨1, by decide⟩, call.params.dimension⟩,
          ⟨if job.logicalLength.val = 2 ^ call.params.dimension.val then ⟨3, by decide⟩ else ⟨4, by decide⟩,
            call.params.dimension⟩] : List NativeScalarBatchWire.Info).map (fun info => info.maxMultiplicands.val)) =
        (ready.jobs.map NativeBabyBearLookupTerminal.Job.logicalLength).flatMap pair := by
      rw [List.flatMap_map]
      apply congrArg (fun pairs => ready.jobs.flatMap pairs)
      funext j
      unfold pair
      split <;> rfl
    rw [leftSide, ← sizes, List.flatMap_map]
    rfl
  · apply call.terminal_truth_of_no_terminal_mismatch program world parent sourceRole helperRole isSource isHelper dummy
      sourceSize helperSize state ready terminal inputs prepared sampled scalar guarded sourceGood helperGood
      point pointEq tables tableCount _ shift
    intro index item opened committed atTable atJob atRoot
    have bound : index < ready.jobs.length := (List.getElem?_eq_some_iff.mp atJob).1
    let i : Fin ready.jobs.length := ⟨index, bound⟩
    have itemEq : item = table i := by
      have atIndex : index < tables.length := tableCount.symm ▸ bound
      rw [List.getElem?_eq_getElem atIndex] at atTable
      exact (Option.some.inj atTable).symm.trans (List.getElem_ofFn ..)
    have jobEq : opened = job i := Option.some.inj (atJob.symm.trans (List.getElem?_eq_getElem bound))
    have rootEq : committed = root i := Option.some.inj
      (atRoot.symm.trans (List.getElem?_eq_getElem (rootsCount.symm ▸ bound)))
    subst item opened committed
    exact ⟨equalityPoint i, compression i, equality i, (weights i).trans (native_powers_eq _ _), rfl⟩

open NativeBabyBearLookupPolynomial (commitmentTables truth) in
open NativeExtensionFields (babyBearBasis) in
/-- The prelude's initial claim differs from the actual reconstructed
commitment tables for this invocation. -/
def Invocation.FalseScalarClaim {A : Type} (call : Invocation) (parent : Transcript)
    (ambient : Program A) (world : World) (geometry : ScalarHealingGeometry call.params)
    (dummy : Digest) : Prop :=
  ∃ state ready next,
    (run (prepare call.params call.helper call.registry call.data call.helpers.length parent) world).run.1 = some state ∧
    (run (NativeBabyBearLookupPrelude.prepare call.params.dimension call.data.requests call.data.roots call.params.lookupFuel
      call.params.equalityFuel (NativeBabyBearLookupChild.forkedBytes call.data state.parent world)) world).run.1 = some ready ∧
    let machine := (NativeLookupBatch.execute babyBearBasis 31 call.params.lookupFuel
      (NativeLookupBatch.initial (NativeBabyBearLookupPrelude.schedule call.data.requests)
        (NativeBabyBearLookupChild.forkedBytes call.data state.parent world)) world).1
    machine.control = .finished next ∧
    let equalities := (run (NativeLookupEquality.request babyBearBasis 31 call.params.dimension.val call.params.equalityFuel
      next call.data.roots.val call.data.roots.property) world).run.1.draws.map (fun draw => draw.coefficients.values)
    let tables := commitmentTables call.params.dimension ready.jobs call.data.roots.val
      (machine.completed.map fun entry => entry.selection.draws.map fun draw => draw.coefficients.values) equalities
      geometry.source geometry.helper geometry.isSource geometry.isHelper geometry.sourceSize geometry.helperSize
      state dummy (sourceReferenceLog ambient world dummy)
    ready.statement.claims.val.map NativeFieldWire.babyExtensionValue ≠ truth tables []

open NativeBabyBearScalarBatch (verify_point_length statementBytes roundMessages roundBytes) in
open NativeBabyBearLookupChild (grouped multiplicities forkedBytes) in
open NativeBabyBearColumnAuthentication (rowCodec) in
set_option maxHeartbeats 900000 in
/-- On an accepted registered call, a false initial claim with truthful
terminal openings attains the first-read event charged by the work bound. -/
theorem Invocation.scalarHealing_of_falseClaim_of_preflight {A : Type} (call : Invocation) (parent : Transcript)
    (ambient : Program A) (world : World) (geometry : ScalarHealingGeometry call.params)
    (dummy : Digest) (returned : Transcript)
    (accepted : (run ({ call with parent := parent } : Invocation).program world).run.1 = some returned)
    (included : (run ({ call with parent := parent } : Invocation).program world).run.2.Sublist
      (run ambient world).run.2)
    (falseClaim : call.FalseScalarClaim parent ambient world geometry dummy)
    (good : ScalarHealingGood ambient world dummy)
    (sourceGood : ¬TerminalSourceMismatch ambient world call.params call.helper call.registry call.data parent
      call.helpers.length geometry.source geometry.isSource dummy)
    (helperGood : ¬call.terminalHelperMismatch ambient world parent geometry.helper geometry.isHelper dummy)
    (framed : NativeTranscriptFraming.Framed parent) (prepareFits : PrepareFramesFit call.data call.registry)
    (groupFits : (grouped call.data.requests).length < TranscriptFrame.lengthLimit)
    (flatFits : (rowCodec.encode ⟨multiplicities call.data.requests, call.data.flatFits⟩).length <
      TranscriptFrame.lengthLimit)
    (rootsFit : (NativeRootMessage.encode call.data.roots.val call.data.roots.property).length < TranscriptFrame.lengthLimit)
    (statementFits : ∀ state ready,
      (run (prepare call.params call.helper call.registry call.data call.helpers.length parent) world).run.1 = some state →
      (run (NativeBabyBearLookupPrelude.prepare call.params.dimension call.data.requests call.data.roots call.params.lookupFuel
        call.params.equalityFuel (forkedBytes call.data state.parent world)) world).run.1 =
          some ready → (statementBytes ready.statement).length < TranscriptFrame.lengthLimit)
    (roundFits : ∀ state ready,
      (run (prepare call.params call.helper call.registry call.data call.helpers.length parent) world).run.1 = some state →
      (run (NativeBabyBearLookupPrelude.prepare call.params.dimension call.data.requests call.data.roots call.params.lookupFuel
        call.params.equalityFuel (forkedBytes call.data state.parent world)) world).run.1 = some ready →
      NativeBabyBearScalarBatch.preflight ready.statement call.data.proof = true →
      ∀ index messages, roundMessages index call.data.proof = some messages →
        (roundBytes index messages).length < TranscriptFrame.lengthLimit) :
    ∃ position input, Nonempty (ScalarHealingAt ambient world call.params geometry dummy position input) := by
  obtain ⟨state, _, finished, _, prepared, _, executed, _, _, _, _, childLog⟩ :=
    acceptedVerify_sourceRun call.params call.helper call.registry call.data parent call.helperFuel call.sourceFuel
      call.helpers call.openings world returned accepted
  obtain ⟨ready, terminal, sampled, scalar, guarded, _, _⟩ :=
    NativeBabyBearLookupChild.program_terminal_origin call.params call.data state.parent world finished executed
  obtain ⟨falseState, falseReady, next, falsePrepared, falseSampled, done, wrong⟩ := falseClaim
  have sameState := Option.some.inj (falsePrepared.symm.trans prepared)
  subst falseState
  have sameReady := Option.some.inj (falseSampled.symm.trans sampled)
  subst falseReady
  obtain ⟨info, selected, pointLength⟩ :=
    verify_point_length ready.statement call.data.proof call.params.scalarFuel ready.transcript terminal world scalar
  have layout := NativeBabyBearLookupPrelude.prepare_info_layout call.params.dimension call.data.requests
    call.data.roots call.params.lookupFuel call.params.equalityFuel (forkedBytes call.data state.parent world)
    world ready sampled
  have infoDimension : info.numVariables.val = call.params.dimension.val := by
    obtain ⟨job, _, member⟩ := List.mem_flatMap.mp (layout ▸ List.mem_of_head? selected)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> rfl
  have dimension := pointLength.trans infoDimension
  let point := fun i : Fin call.params.dimension.val => terminal.point.get (Fin.cast dimension.symm i)
  have pointEq : terminal.point = List.ofFn point := by
    exact (List.ofFn_get terminal.point).symm.trans (List.ofFn_congr dimension terminal.point.get)
  have shift := acceptedPrepare_dimension_lt call.params call.helper call.registry call.data call.helpers.length
    parent world state prepared
  obtain ⟨actualNext, actualDone, roundDimension, degrees, honest⟩ :=
    call.commitment_batch_of_no_terminal_mismatch ambient world parent geometry.source geometry.helper
      geometry.isSource geometry.isHelper dummy geometry.sourceSize geometry.helperSize state ready terminal finished.inputs
      prepared sampled scalar guarded sourceGood helperGood point pointEq shift
  have sameNext := NativeLookupBatch.Control.finished.inj (actualDone.symm.trans done)
  subst actualNext
  have checked : NativeBabyBearScalarBatch.preflight ready.statement call.data.proof = true := by
    by_contra rejected
    simp only [NativeBabyBearScalarBatch.verify, ite_eq_right rejected] at scalar
    change (none : Option NativeBabyBearScalarBatch.Terminal) = some terminal at scalar
    contradiction
  obtain ⟨before, packet, first, view, reference, parsed, count, hit⟩ :=
    scalar_healing_reference ambient world call.params call.helper call.registry call.data call.helpers.length
      parent state finished ready terminal next prepared executed (childLog.trans included) sampled scalar
      prepareFits framed groupFits flatFits rootsFit (statementFits state ready prepared sampled)
      (roundFits state ready prepared sampled checked)
      good.coverage geometry.source geometry.helper geometry.isSource geometry.isHelper geometry.sourceSize
      geometry.helperSize dummy done roundDimension degrees wrong honest
  exact ⟨first.position, _, ⟨⟨before.transcript, packet, rfl, first, rfl, view, parsed, reference, count, hit⟩⟩⟩
open NativeBabyBearScalarBatch (roundMessages roundBytes statementBytes) in
open NativeBabyBearLookupChild (forkedBytes grouped multiplicities) in
open NativeBabyBearColumnAuthentication (rowCodec) in
theorem Invocation.scalarHealing_of_falseClaim {A : Type} (call : Invocation) (parent : Transcript)
    (ambient : Program A) (world : World) (geometry : ScalarHealingGeometry call.params)
    (dummy : Digest) (returned : Transcript)
    (accepted : (run ({ call with parent := parent } : Invocation).program world).run.1 = some returned)
    (included : (run ({ call with parent := parent } : Invocation).program world).run.2.Sublist
      (run ambient world).run.2)
    (falseClaim : call.FalseScalarClaim parent ambient world geometry dummy)
    (good : ScalarHealingGood ambient world dummy)
    (sourceGood : ¬TerminalSourceMismatch ambient world call.params call.helper call.registry call.data parent
      call.helpers.length geometry.source geometry.isSource dummy)
    (helperGood : ¬call.terminalHelperMismatch ambient world parent geometry.helper geometry.isHelper dummy)
    (framed : NativeTranscriptFraming.Framed parent) (prepareFits : PrepareFramesFit call.data call.registry)
    (groupFits : (grouped call.data.requests).length < TranscriptFrame.lengthLimit)
    (flatFits : (rowCodec.encode ⟨multiplicities call.data.requests, call.data.flatFits⟩).length <
      TranscriptFrame.lengthLimit)
    (rootsFit : (NativeRootMessage.encode call.data.roots.val call.data.roots.property).length < TranscriptFrame.lengthLimit)
    (statementFits : ∀ state ready,
      (run (prepare call.params call.helper call.registry call.data call.helpers.length parent) world).run.1 = some state →
      (run (NativeBabyBearLookupPrelude.prepare call.params.dimension call.data.requests call.data.roots call.params.lookupFuel
        call.params.equalityFuel (forkedBytes call.data state.parent world)) world).run.1 =
          some ready → (statementBytes ready.statement).length < TranscriptFrame.lengthLimit)
    (roundFits : ∀ index messages, roundMessages index call.data.proof = some messages →
      (roundBytes index messages).length < TranscriptFrame.lengthLimit) :
    ∃ position input, Nonempty (ScalarHealingAt ambient world call.params geometry dummy position input) :=
  call.scalarHealing_of_falseClaim_of_preflight parent ambient world geometry dummy returned accepted included
    falseClaim good sourceGood helperGood framed prepareFits groupFits flatFits rootsFit statementFits
    (fun _ _ _ _ _ => roundFits)


section

local instance : DecidableEq Digest := NativeGoldColumnAuthentication.digestDecidableEq

theorem Invocation.call_helper_failure {A : Type} (program : Program A) (call : Invocation)
    (helperRole : NativeBrakedownCalibration.Role) (isHelper : helperRole = .helper ∨ helperRole = .finalHelper)
    (dummy : Digest)
    (parent : Transcript) (world : World)
    (framed : NativeTranscriptFraming.Framed parent) (prepareFits : PrepareFramesFit call.data call.registry)
    (groupFits : (NativeBabyBearLookupChild.grouped call.data.requests).length < TranscriptFrame.lengthLimit)
    (flatFits : (NativeBabyBearColumnAuthentication.rowCodec.encode
      ⟨NativeBabyBearLookupChild.multiplicities call.data.requests, call.data.flatFits⟩).length < TranscriptFrame.lengthLimit)
    (openingFits : ∀ state requests finished,
      (run (prepare call.params call.helper call.registry call.data call.helpers.length parent) world).run.1 = some state →
      NativeBabyBearLookupChild.wireRequests call.data.requests = some requests →
      (run (NativeBabyBearLookupChild.program call.params call.data state.parent) world).run.1 = some finished →
      (∀ items, NativeBabyBearSingleOpening.checkedHelperItems (call.data.requests.val.map Request.repetitions)
        call.data.roots.val finished.inputs.helperClaims call.helpers = some items →
        ∀ item ∈ items, (NativeBabyBearSingleOpening.queryBytes item.root finished.inputs.helperQuery item.claim).length <
          TranscriptFrame.lengthLimit ∧
          (NativeBabyBearSingleOpening.responsesCodec.encode item.responses).length < TranscriptFrame.lengthLimit) ∧
      NativeBabyBearBatchTranscript.LookupClaimFramesFit finished.inputs.source.query call.data.sourceValues ∧
      (∀ next after,
        (run (NativeBabyBearBatchTranscript.collectSourceClaims { state with parent := next }
          (fun slot => ((call.registry.val[slot]?).map Source.parameters).getD call.helper)
          requests finished.inputs.source.query call.data.sourceValues) world).run.1 = some after →
        NativeBabyBearBatchTranscript.SourceFramesFit after.state call.openings))
    (output : Transcript)
    (opened : (run ({ call with parent := parent } : Invocation).program world).run.1 = some output)
    (included : (run ({ call with parent := parent } : Invocation).program world).run.2.Sublist (run program world).run.2)
    (padding : call.params.helperPadding = 0)
    (built : NativeBrakedownParameters.build NativeGoldBlockCode.description call.helper =
      some (ClosedByteMachineBabyBearFieldWork.roleGeometry helperRole))
    (widthEq : call.helper.width.val = 6)
    (leftEq : call.helper.leftVariables.val = left .babyBear helperRole)
    (blocksEq : call.helper.code.messageBlocks.val = message .babyBear helperRole)
    (power : call.helper.code.blocks.val = 2 ^ (ClosedByteMachineBabyBearFieldWork.roleGeometry helperRole).height)
    (quota : 544 ≤ call.helper.queries.val)
    (mismatch : call.terminalHelperMismatch program world parent helperRole isHelper dummy)
    (safe : CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2) :
    NativeBabyBearLookupTerminal.HelperOpeningFailure program world parent.profile dummy := by
  obtain ⟨state, ready, terminal, prepared, sampled, scalar, point, pointEq,
    ordinal, root, advertised, raw, columns, atRoot, atHelper, atPacket, wrong⟩ := mismatch
  have actualPoint state' ready' terminal'
      (prepared' : (run (prepare call.params call.helper call.registry call.data call.helpers.length parent) world).run.1 =
        some state')
      (sampled' : (run (NativeBabyBearLookupPrelude.prepare call.params.dimension call.data.requests call.data.roots
        call.params.lookupFuel call.params.equalityFuel (NativeBabyBearLookupChild.forkedBytes call.data state'.parent world))
        world).run.1 = some ready')
      (scalar' : (run (NativeBabyBearScalarBatch.verify ready'.statement call.data.proof call.params.scalarFuel
        ready'.transcript) world).run.1 = some terminal') : terminal'.point = List.ofFn point := by
    have stateEq := Option.some.inj (prepared'.symm.trans prepared)
    subst state'
    have readyEq := Option.some.inj (sampled'.symm.trans sampled)
    subst ready'
    have terminalEq := Option.some.inj (scalar'.symm.trans scalar)
    subst terminal'
    exact pointEq
  exact acceptedVerify_helper_failure program call.params call.helper call.registry call.data parent call.helperFuel
    call.sourceFuel call.helpers call.openings world framed prepareFits groupFits flatFits openingFits output opened
    ordinal root advertised raw columns atRoot atHelper atPacket helperRole isHelper dummy padding point actualPoint
    built widthEq leftEq blocksEq power quota included safe wrong

/-- An indexed registered helper failure is classified in the ambient
accepting trace, using the input supplied by the actual scheduled prefix. -/
theorem Invocation.stage_helper_failure {A : Type} (program : Program A) (call : Invocation)
    (helperRole role : NativeBrakedownCalibration.Role) (isHelper : helperRole = .helper ∨ helperRole = .finalHelper)
    (dummy : Digest)
    (parent : Transcript) (world : World)
    (framed : NativeTranscriptFraming.Framed parent) (prepareFits : PrepareFramesFit call.data call.registry)
    (groupFits : (NativeBabyBearLookupChild.grouped call.data.requests).length < TranscriptFrame.lengthLimit)
    (flatFits : (NativeBabyBearColumnAuthentication.rowCodec.encode
      ⟨NativeBabyBearLookupChild.multiplicities call.data.requests, call.data.flatFits⟩).length < TranscriptFrame.lengthLimit)
    (openingFits : ∀ state requests finished,
      (run (prepare call.params call.helper call.registry call.data call.helpers.length parent) world).run.1 = some state →
      NativeBabyBearLookupChild.wireRequests call.data.requests = some requests →
      (run (NativeBabyBearLookupChild.program call.params call.data state.parent) world).run.1 = some finished →
      (∀ items, NativeBabyBearSingleOpening.checkedHelperItems (call.data.requests.val.map Request.repetitions)
        call.data.roots.val finished.inputs.helperClaims call.helpers = some items →
        ∀ item ∈ items, (NativeBabyBearSingleOpening.queryBytes item.root finished.inputs.helperQuery item.claim).length <
          TranscriptFrame.lengthLimit ∧
          (NativeBabyBearSingleOpening.responsesCodec.encode item.responses).length < TranscriptFrame.lengthLimit) ∧
      NativeBabyBearBatchTranscript.LookupClaimFramesFit finished.inputs.source.query call.data.sourceValues ∧
      (∀ next after,
        (run (NativeBabyBearBatchTranscript.collectSourceClaims { state with parent := next }
          (fun slot => ((call.registry.val[slot]?).map Source.parameters).getD call.helper)
          requests finished.inputs.source.query call.data.sourceValues) world).run.1 = some after →
        NativeBabyBearBatchTranscript.SourceFramesFit after.state call.openings))
    (stages : List VerifierStage) (start : Transcript) (index : Fin stages.length)
    (scheduled : stages.get index = call.stage helperRole role)
    (prefixAccepted : (run (runVerifierStages (stages.take index.val) start) world).run.1 = some parent)
    (returned : Transcript)
    (accepted : (run (runVerifierStages stages start) world).run.1 = some returned)
    (included : (run (runVerifierStages stages start) world).run.2.Sublist (run program world).run.2)
    (padding : call.params.helperPadding = 0)
    (built : NativeBrakedownParameters.build NativeGoldBlockCode.description call.helper =
      some (ClosedByteMachineBabyBearFieldWork.roleGeometry helperRole))
    (widthEq : call.helper.width.val = 6)
    (leftEq : call.helper.leftVariables.val = left .babyBear helperRole)
    (blocksEq : call.helper.code.messageBlocks.val = message .babyBear helperRole)
    (power : call.helper.code.blocks.val = 2 ^ (ClosedByteMachineBabyBearFieldWork.roleGeometry helperRole).height)
    (quota : 544 ≤ call.helper.queries.val)
    (mismatch : call.terminalHelperMismatch program world parent helperRole isHelper dummy)
    (safe : CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2) :
    NativeBabyBearLookupTerminal.HelperOpeningFailure program world parent.profile dummy := by
  obtain ⟨input, output, prefixRun, opened, trace⟩ :=
    runVerifierStages_stageLog stages start world returned accepted index
  have same := Option.some.inj (prefixRun.symm.trans prefixAccepted)
  subst input
  rw [scheduled] at opened trace
  exact call.call_helper_failure program helperRole isHelper dummy parent world framed
    prepareFits groupFits flatFits openingFits output opened (trace.trans included)
    padding built widthEq leftEq blocksEq power quota mismatch safe

theorem Invocation.call_comparison_failure {A : Type} (program : Program A) (call : Invocation)
    (helperRole role : NativeBrakedownCalibration.Role) (isHelper : helperRole = .helper ∨ helperRole = .finalHelper)
    (isSource : role = .source ∨ role = .finalSource)
    (dummy : Digest)
    (parent : Transcript) (world : World)
    (framed : NativeTranscriptFraming.Framed parent) (prepareFits : PrepareFramesFit call.data call.registry)
    (groupFits : (NativeBabyBearLookupChild.grouped call.data.requests).length < TranscriptFrame.lengthLimit)
    (flatFits : (NativeBabyBearColumnAuthentication.rowCodec.encode
      ⟨NativeBabyBearLookupChild.multiplicities call.data.requests, call.data.flatFits⟩).length < TranscriptFrame.lengthLimit)
    (openingFits : ∀ state requests finished,
      (run (prepare call.params call.helper call.registry call.data call.helpers.length parent) world).run.1 = some state →
      NativeBabyBearLookupChild.wireRequests call.data.requests = some requests →
      (run (NativeBabyBearLookupChild.program call.params call.data state.parent) world).run.1 = some finished →
      (∀ items, NativeBabyBearSingleOpening.checkedHelperItems (call.data.requests.val.map Request.repetitions)
        call.data.roots.val finished.inputs.helperClaims call.helpers = some items →
        ∀ item ∈ items, (NativeBabyBearSingleOpening.queryBytes item.root finished.inputs.helperQuery item.claim).length <
          TranscriptFrame.lengthLimit ∧
          (NativeBabyBearSingleOpening.responsesCodec.encode item.responses).length < TranscriptFrame.lengthLimit) ∧
      NativeBabyBearBatchTranscript.LookupClaimFramesFit finished.inputs.source.query call.data.sourceValues ∧
      (∀ next after,
        (run (NativeBabyBearBatchTranscript.collectSourceClaims { state with parent := next }
          (fun slot => ((call.registry.val[slot]?).map Source.parameters).getD call.helper)
          requests finished.inputs.source.query call.data.sourceValues) world).run.1 = some after →
        NativeBabyBearBatchTranscript.SourceFramesFit after.state call.openings))
    (output : Transcript)
    (opened : (run ({ call with parent := parent } : Invocation).program world).run.1 = some output)
    (included : (run ({ call with parent := parent } : Invocation).program world).run.2.Sublist (run program world).run.2)
    (helperPadding : call.params.helperPadding = 0)
    (built : NativeBrakedownParameters.build NativeGoldBlockCode.description call.helper =
      some (ClosedByteMachineBabyBearFieldWork.roleGeometry helperRole))
    (widthEq : call.helper.width.val = 6)
    (leftEq : call.helper.leftVariables.val = left .babyBear helperRole)
    (blocksEq : call.helper.code.messageBlocks.val = message .babyBear helperRole)
    (power : call.helper.code.blocks.val = 2 ^ (ClosedByteMachineBabyBearFieldWork.roleGeometry helperRole).height)
    (quota : 544 ≤ call.helper.queries.val)
    (sourcePadding : call.params.sourcePadding = 2)
    (dimensions : call.params.sourceVariables = left .babyBear role + (roleVariables .babyBear role - left .babyBear role))
    (calibrated : ∀ slot < call.registry.val.length,
      SourceBatchCalibration role (((call.registry.val[slot]?).map Source.parameters).getD call.helper))
    (mismatch : TerminalSourceMismatch program world call.params call.helper call.registry call.data parent
        call.helpers.length role isSource dummy ∨
      call.terminalHelperMismatch program world parent helperRole isHelper dummy)
    (safe : CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2) :
    SourceOpeningFailure program world parent.profile dummy .source ∨
      SourceOpeningFailure program world parent.profile dummy .finalSource ∨
      NativeBabyBearLookupTerminal.HelperOpeningFailure program world parent.profile dummy := by
  rcases mismatch with source | helper
  · have failed := acceptedVerify_source_failure program call.params call.helper call.registry role isSource dummy
      call.data parent call.helperFuel call.sourceFuel call.helpers call.openings world framed
      prepareFits groupFits flatFits openingFits output opened included sourcePadding dimensions calibrated source safe
    rcases isSource with rfl | rfl
    · exact Or.inl failed
    · exact Or.inr (Or.inl failed)
  · exact Or.inr (Or.inr (call.call_helper_failure program helperRole isHelper dummy parent world framed
      prepareFits groupFits flatFits openingFits output opened included
      helperPadding built widthEq leftEq blocksEq power quota helper safe))

/-- Classify either kind of terminal mismatch at an executed comparison
stage, using the role and profile required by the shared work bound. -/
theorem Invocation.stage_comparison_failure {A : Type} (program : Program A) (call : Invocation)
    (helperRole role : NativeBrakedownCalibration.Role) (isHelper : helperRole = .helper ∨ helperRole = .finalHelper)
    (isSource : role = .source ∨ role = .finalSource)
    (dummy : Digest)
    (parent : Transcript) (world : World)
    (framed : NativeTranscriptFraming.Framed parent) (prepareFits : PrepareFramesFit call.data call.registry)
    (groupFits : (NativeBabyBearLookupChild.grouped call.data.requests).length < TranscriptFrame.lengthLimit)
    (flatFits : (NativeBabyBearColumnAuthentication.rowCodec.encode
      ⟨NativeBabyBearLookupChild.multiplicities call.data.requests, call.data.flatFits⟩).length < TranscriptFrame.lengthLimit)
    (openingFits : ∀ state requests finished,
      (run (prepare call.params call.helper call.registry call.data call.helpers.length parent) world).run.1 = some state →
      NativeBabyBearLookupChild.wireRequests call.data.requests = some requests →
      (run (NativeBabyBearLookupChild.program call.params call.data state.parent) world).run.1 = some finished →
      (∀ items, NativeBabyBearSingleOpening.checkedHelperItems (call.data.requests.val.map Request.repetitions)
        call.data.roots.val finished.inputs.helperClaims call.helpers = some items →
        ∀ item ∈ items, (NativeBabyBearSingleOpening.queryBytes item.root finished.inputs.helperQuery item.claim).length <
          TranscriptFrame.lengthLimit ∧
          (NativeBabyBearSingleOpening.responsesCodec.encode item.responses).length < TranscriptFrame.lengthLimit) ∧
      NativeBabyBearBatchTranscript.LookupClaimFramesFit finished.inputs.source.query call.data.sourceValues ∧
      (∀ next after,
        (run (NativeBabyBearBatchTranscript.collectSourceClaims { state with parent := next }
          (fun slot => ((call.registry.val[slot]?).map Source.parameters).getD call.helper)
          requests finished.inputs.source.query call.data.sourceValues) world).run.1 = some after →
        NativeBabyBearBatchTranscript.SourceFramesFit after.state call.openings))
    (stages : List VerifierStage) (start : Transcript) (index : Fin stages.length)
    (scheduled : stages.get index = call.stage helperRole role)
    (prefixAccepted : (run (runVerifierStages (stages.take index.val) start) world).run.1 = some parent)
    (returned : Transcript)
    (accepted : (run (runVerifierStages stages start) world).run.1 = some returned)
    (included : (run (runVerifierStages stages start) world).run.2.Sublist (run program world).run.2)
    (helperPadding : call.params.helperPadding = 0)
    (built : NativeBrakedownParameters.build NativeGoldBlockCode.description call.helper =
      some (ClosedByteMachineBabyBearFieldWork.roleGeometry helperRole))
    (widthEq : call.helper.width.val = 6)
    (leftEq : call.helper.leftVariables.val = left .babyBear helperRole)
    (blocksEq : call.helper.code.messageBlocks.val = message .babyBear helperRole)
    (power : call.helper.code.blocks.val = 2 ^ (ClosedByteMachineBabyBearFieldWork.roleGeometry helperRole).height)
    (quota : 544 ≤ call.helper.queries.val)
    (sourcePadding : call.params.sourcePadding = 2)
    (dimensions : call.params.sourceVariables = left .babyBear role + (roleVariables .babyBear role - left .babyBear role))
    (calibrated : ∀ slot < call.registry.val.length,
      SourceBatchCalibration role (((call.registry.val[slot]?).map Source.parameters).getD call.helper))
    (mismatch : TerminalSourceMismatch program world call.params call.helper call.registry call.data parent
        call.helpers.length role isSource dummy ∨
      call.terminalHelperMismatch program world parent helperRole isHelper dummy)
    (safe : CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2) :
    SourceOpeningFailure program world parent.profile dummy .source ∨
      SourceOpeningFailure program world parent.profile dummy .finalSource ∨
      NativeBabyBearLookupTerminal.HelperOpeningFailure program world parent.profile dummy := by
  obtain ⟨input, output, prefixRun, opened, trace⟩ :=
    runVerifierStages_stageLog stages start world returned accepted index
  have same := Option.some.inj (prefixRun.symm.trans prefixAccepted)
  subst input
  rw [scheduled] at opened trace
  exact call.call_comparison_failure program helperRole role isHelper isSource dummy parent world framed
    prepareFits groupFits flatFits openingFits output opened (trace.trans included)
    helperPadding built widthEq leftEq blocksEq power quota sourcePadding dimensions calibrated mismatch safe


end

open MeasureTheory ProbabilityTheory in
open ClosedByteMachine (Instruction State Tape take initialise) in
open InputIndexedOracle (law) in
open ClosedByteMachineBabyBearFieldWork (OpeningKeyBudget) in
/-- The receipt and field events are common to both source roles. Pay
those charges once in a shared trace, with separate sparse-column bounds. -/
theorem mixed_source_mismatch_le_work {A : Type} (code : List Instruction) (publicData : Input)
    (privateData : Tape → Input) (fuel : ℕ) (verify : State → Program A)
    (profile dummy : Digest) (fieldBudget : ENNReal) (indexBudget : ℕ) (mismatch : Set World)
    (fieldCovered : ∀ world, OpeningKeyBudget profile
      (verify (run (take code publicData fuel (initialise code privateData)) world).run.1) world fieldBudget)
    (indexCovered : ∀ world, NativeBabyBearBatchIndexKey.KeyBudget
      (verify (run (take code publicData fuel (initialise code privateData)) world).run.1) world indexBudget)
    (fails : ∀ world ∈ mismatch, let attacker := take code publicData fuel (initialise code privateData)
      let composed := OracleProgram.bind attacker verify
      NativeBabyBearBatchIndexKey.FieldBeforeIndex (run (verify (run attacker world).run.1) world).run.2 ∧
      (SourceOpeningFailure composed world profile dummy .source ∨
        SourceOpeningFailure composed world profile dummy .finalSource)) :
    let work := ClosedByteMachineWork.expectedWork code publicData privateData
    law mismatch ≤ (1 / (2 : ENNReal)^142) * work +
      (ClosedByteMachineBabyBearFieldWork.rate * work + fieldBudget) +
      (1 / (2 : ENNReal)^141) * (work + indexBudget) +
      (1 / (2 : ENNReal)^141) * (work + indexBudget) := by
  intro work
  let attacker := take code publicData fuel (initialise code privateData)
  let composed := OracleProgram.bind attacker verify
  let finalColumns : Set World := {world | ∃ position,
    NativeBabyBearBatchIndexKey.sparseEventAt composed profile dummy .finalSource position world}
  have sourceRisk : law (mismatch \ finalColumns) ≤ (1 / (2 : ENNReal)^142) * work +
      (ClosedByteMachineBabyBearFieldWork.rate * work + fieldBudget) +
      (1 / (2 : ENNReal)^141) * (work + indexBudget) := by
    apply terminal_source_mismatch_le_work code publicData privateData fuel verify profile dummy .source
      fieldBudget indexBudget _ fieldCovered indexCovered
    rintro world ⟨member, noFinal⟩
    obtain ⟨ordered, failure | failure⟩ := fails world member
    · exact ⟨ordered, failure⟩
    · rcases failure with receipt | field | columns
      · exact ⟨ordered, Or.inl receipt⟩
      · exact ⟨ordered, Or.inr (Or.inl field)⟩
      · exact (noFinal columns).elim
  have finalRisk : law finalColumns ≤ (1 / (2 : ENNReal)^141) * (work + indexBudget) :=
    NativeBabyBearBatchIndexKey.sparse_lifetime_le_work_add_budget code publicData privateData
      fuel verify profile dummy .finalSource indexBudget indexCovered
  refine (measure_mono (t := (mismatch \ finalColumns) ∪ finalColumns) ?_).trans
    ((measure_union_le _ _).trans (add_le_add sourceRisk finalRisk))
  intro world member
  by_cases final : world ∈ finalColumns
  · exact Or.inr final
  · exact Or.inl ⟨member, final⟩


open MeasureTheory ProbabilityTheory in
open ClosedByteMachine (Instruction State Tape take initialise) in
open InputIndexedOracle (law) in
open ClosedByteMachineBabyBearFieldWork (OpeningKeyBudget) in
/-- Use one verifier execution for the blind and final source failures.
The scheduler and starting transcript may depend on the handoff state. -/
theorem runVerifierStages_source_mismatch_le_work (code : List Instruction) (publicData : Input)
    (privateData : Tape → Input) (fuel : ℕ) (schedule : ClosedByteMachine.State → List VerifierStage)
    (start : ClosedByteMachine.State → Transcript) (profile dummy : Digest)
    (fieldBudget : ENNReal) (indexBudget : ℕ) (mismatch : Set World)
    (covered : ∀ world,
      let attacker := take code publicData fuel (initialise code privateData)
      let state := (run attacker world).run.1
      let stages := schedule state
      let valid := fun input : Transcript => NativeTranscriptFraming.Framed input ∧ input.profile = profile
      valid (start state) ∧ (stages.map VerifierStage.fieldBudget).sum ≤ fieldBudget ∧
      (stages.map VerifierStage.indexBudget).sum ≤ indexBudget ∧
      (∀ stage ∈ stages, ∀ input, valid input →
        OpeningKeyBudget profile (stage.runFrom input) world stage.fieldBudget ∧
        NativeBabyBearBatchIndexKey.KeyBudget (stage.runFrom input) world stage.indexBudget ∧
        (∀ returned, (run (stage.runFrom input) world).run.1 = some returned →
          valid returned ∧ NativeBabyBearBatchIndexKey.FieldBeforeIndex (run (stage.runFrom input) world).run.2)))
    (fails : ∀ world ∈ mismatch,
      let attacker := take code publicData fuel (initialise code privateData)
      let program := bind attacker (fun state => runVerifierStages (schedule state) (start state))
      (∃ returned : Transcript, (run program world).run.1 = some returned) ∧
        (SourceOpeningFailure program world profile dummy .source ∨
          SourceOpeningFailure program world profile dummy .finalSource)) :
    let work := ClosedByteMachineWork.expectedWork code publicData privateData
    law mismatch ≤ (1 / (2 : ENNReal)^142) * work +
      (ClosedByteMachineBabyBearFieldWork.rate * work + fieldBudget) +
      (1 / (2 : ENNReal)^141) * (work + indexBudget) +
      (1 / (2 : ENNReal)^141) * (work + indexBudget) := by
  intro work
  let verifier := fun state => runVerifierStages (schedule state) (start state)
  have bounds (world : World) :=
    runVerifierStages_coverage (schedule (run (take code publicData fuel (initialise code privateData)) world).run.1)
      (start (run (take code publicData fuel (initialise code privateData)) world).run.1)
      world profile _ (covered world).1 (covered world).2.2.2
  apply mixed_source_mismatch_le_work code publicData privateData fuel verifier profile dummy fieldBudget indexBudget mismatch
  · intro world
    obtain ⟨keys, weight, selected⟩ := (bounds world).1
    exact ⟨keys, weight.trans (covered world).2.1, selected⟩
  · intro world
    obtain ⟨keys, count, selected⟩ := (bounds world).2.1
    exact ⟨keys, count.trans (covered world).2.2.1, selected⟩
  · intro world hit
    obtain ⟨⟨returned, accepted⟩, failed⟩ := fails world hit
    change (run (OracleProgram.bind (take code publicData fuel (initialise code privateData)) verifier) world).run.1 =
      some returned at accepted
    rw [OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
    exact ⟨((bounds world).2.2 returned accepted).2, failed⟩


/-- The registered comparison calls occur in blind-half order, followed
by the final key-switch comparison. Other verifier work stays in order. -/
def comparisonStages (before between beforeFinal afterFinal : List VerifierStage)
    (leftHalf rightHalf finalLookup : Invocation) : List VerifierStage :=
  before ++ [leftHalf.stage .helper .source] ++ between ++
    [rightHalf.stage .helper .source] ++ beforeFinal ++
    [finalLookup.stage .finalHelper .finalSource] ++ afterFinal

open ClosedByteMachineBabyBearFieldWork (roleRate) in
/-- Bound the representative comparison calls, leaving the other stages'
key charges explicit. -/
theorem comparisonStages_budget (before between beforeFinal afterFinal : List VerifierStage)
    (leftHalf rightHalf finalLookup : Invocation)
    (leftHelpers : (leftHalf.data.requests.val.map Request.repetitions).sum ≤ 4)
    (leftSlots : leftHalf.registry.val.length ≤ 9)
    (rightHelpers : (rightHalf.data.requests.val.map Request.repetitions).sum ≤ 4)
    (rightSlots : rightHalf.registry.val.length ≤ 9)
    (finalHelpers : (finalLookup.data.requests.val.map Request.repetitions).sum ≤ 7)
    (finalSlots : finalLookup.registry.val.length ≤ 15) :
    let schedule := comparisonStages before between beforeFinal afterFinal leftHalf rightHalf finalLookup
    let other := before ++ between ++ beforeFinal ++ afterFinal
    (schedule.map VerifierStage.fieldBudget).sum ≤ (other.map VerifierStage.fieldBudget).sum +
      (4 * roleRate .helper + 9 * roleRate .source) +
      (4 * roleRate .helper + 9 * roleRate .source) +
      (7 * roleRate .finalHelper + 15 * roleRate .finalSource) ∧
    (schedule.map VerifierStage.indexBudget).sum ≤ (other.map VerifierStage.indexBudget).sum + 33 ∧
    (schedule.map VerifierStage.columnBudget).sum ≤ (other.map VerifierStage.columnBudget).sum + 15 := by
  intro schedule other
  obtain ⟨leftField, leftIndex⟩ := leftHalf.budgets_le .helper .source 4 9 leftHelpers leftSlots
  obtain ⟨rightField, rightIndex⟩ := rightHalf.budgets_le .helper .source 4 9 rightHelpers rightSlots
  obtain ⟨finalField, finalIndex⟩ := finalLookup.budgets_le .finalHelper .finalSource 7 15 finalHelpers finalSlots
  constructor
  · have estimate := add_le_add (add_le_add (add_le_add
      (le_refl (other.map VerifierStage.fieldBudget).sum) leftField) rightField) finalField
    simpa only [schedule, other, comparisonStages, List.map_append, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil, add_zero, Invocation.stage,
      zero_add, Nat.cast_ofNat, add_assoc, add_left_comm, add_comm] using estimate
  constructor
  · simp only [schedule, other, comparisonStages, List.map_append, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil, add_zero, Invocation.stage]
    omega


  · simp only [schedule, other, comparisonStages, List.map_append, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil, add_zero, Invocation.stage]
    omega

private theorem stage_at_boundary (earlier later : List VerifierStage) (stage : VerifierStage) :
    ∃ index : Fin (earlier ++ [stage] ++ later).length,
      index.val = earlier.length ∧ (earlier ++ [stage] ++ later).get index = stage := by
  rw [List.append_assoc, List.singleton_append]
  refine ⟨⟨earlier.length, by simp⟩, rfl, ?_⟩
  change (earlier ++ stage :: later)[earlier.length] = stage
  simp only [List.getElem_append_right (Nat.le_refl earlier.length), Nat.sub_self, List.getElem_cons_zero]

theorem comparisonStages_positions (before between beforeFinal afterFinal : List VerifierStage)
    (leftHalf rightHalf finalLookup : Invocation) :
    let stages := comparisonStages before between beforeFinal afterFinal leftHalf rightHalf finalLookup
    (∃ i : Fin stages.length, i.val = before.length ∧ stages.get i = leftHalf.stage .helper .source) ∧
    (∃ i : Fin stages.length, i.val = before.length + 1 + between.length ∧
      stages.get i = rightHalf.stage .helper .source) ∧
    (∃ i : Fin stages.length, i.val = before.length + 1 + between.length + 1 + beforeFinal.length ∧
      stages.get i = finalLookup.stage .finalHelper .finalSource) := by
  intro stages
  have located (earlier later : List VerifierStage) (stage : VerifierStage) (position : ℕ)
      (layout : stages = earlier ++ [stage] ++ later) (length : earlier.length = position) :
      ∃ i : Fin stages.length, i.val = position ∧ stages.get i = stage := by
    rw [layout, ← length]
    exact stage_at_boundary earlier later stage
  refine ⟨located before
    (between ++ [rightHalf.stage .helper .source] ++ beforeFinal ++
      [finalLookup.stage .finalHelper .finalSource] ++ afterFinal) _ _ ?_ rfl, ?_, ?_⟩
  · simp only [stages, comparisonStages, List.append_assoc]
  · apply located (before ++ [leftHalf.stage .helper .source] ++ between)
      (beforeFinal ++ [finalLookup.stage .finalHelper .finalSource] ++ afterFinal)
    · simp only [stages, comparisonStages, List.append_assoc]
    · simp only [List.length_append, List.length_singleton]
  · apply located (before ++ [leftHalf.stage .helper .source] ++ between ++
      [rightHalf.stage .helper .source] ++ beforeFinal) afterFinal
    · simp only [stages, comparisonStages, List.append_assoc]
    · simp only [List.length_append, List.length_singleton]

/-- Framing and calibration for one of the registered comparison calls. -/
structure ComparisonCallFits (call : Invocation) (parent : Transcript) (world : World)
    (helperRole role : NativeBrakedownCalibration.Role) : Prop where
  framed : NativeTranscriptFraming.Framed parent
  preflight : PrepareFramesFit call.data call.registry
  grouped : (NativeBabyBearLookupChild.grouped call.data.requests).length < TranscriptFrame.lengthLimit
  flat : (NativeBabyBearColumnAuthentication.rowCodec.encode
    ⟨NativeBabyBearLookupChild.multiplicities call.data.requests, call.data.flatFits⟩).length < TranscriptFrame.lengthLimit
  opening : ∀ state requests finished,
      (run (prepare call.params call.helper call.registry call.data call.helpers.length parent) world).run.1 = some state →
      NativeBabyBearLookupChild.wireRequests call.data.requests = some requests →
      (run (NativeBabyBearLookupChild.program call.params call.data state.parent) world).run.1 = some finished →
      (∀ items, NativeBabyBearSingleOpening.checkedHelperItems (call.data.requests.val.map Request.repetitions)
        call.data.roots.val finished.inputs.helperClaims call.helpers = some items →
        ∀ item ∈ items, (NativeBabyBearSingleOpening.queryBytes item.root finished.inputs.helperQuery item.claim).length <
          TranscriptFrame.lengthLimit ∧
          (NativeBabyBearSingleOpening.responsesCodec.encode item.responses).length < TranscriptFrame.lengthLimit) ∧
      NativeBabyBearBatchTranscript.LookupClaimFramesFit finished.inputs.source.query call.data.sourceValues ∧
      (∀ next after,
        (run (NativeBabyBearBatchTranscript.collectSourceClaims { state with parent := next }
          (fun slot => ((call.registry.val[slot]?).map Source.parameters).getD call.helper)
          requests finished.inputs.source.query call.data.sourceValues) world).run.1 = some after →
        NativeBabyBearBatchTranscript.SourceFramesFit after.state call.openings)
  helperPadding : call.params.helperPadding = 0
  built : NativeBrakedownParameters.build NativeGoldBlockCode.description call.helper =
      some (ClosedByteMachineBabyBearFieldWork.roleGeometry helperRole)
  widthEq : call.helper.width.val = 6
  leftEq : call.helper.leftVariables.val = left .babyBear helperRole
  blocksEq : call.helper.code.messageBlocks.val = message .babyBear helperRole
  power : call.helper.code.blocks.val = 2 ^ (ClosedByteMachineBabyBearFieldWork.roleGeometry helperRole).height
  quota : 544 ≤ call.helper.queries.val
  sourcePadding : call.params.sourcePadding = 2
  dimensions : call.params.sourceVariables = left .babyBear role + (roleVariables .babyBear role - left .babyBear role)
  calibrated : ∀ slot < call.registry.val.length,
      SourceBatchCalibration role (((call.registry.val[slot]?).map Source.parameters).getD call.helper)

/-- An accepted comparison schedule supplies the actual input of each
lookup, including all intervening verifier work in its prefix. -/
theorem comparisonStages_accepted_calls (before between beforeFinal afterFinal : List VerifierStage)
    (leftHalf rightHalf finalLookup : Invocation) (start returned : Transcript) (world : World)
    (accepted : (run (runVerifierStages
      (comparisonStages before between beforeFinal afterFinal leftHalf rightHalf finalLookup) start) world).run.1 =
        some returned) :
    let stages := comparisonStages before between beforeFinal afterFinal leftHalf rightHalf finalLookup
    let visited := fun (prefixStages : List VerifierStage) (stage : VerifierStage) =>
      ∃ input output,
        (run (runVerifierStages prefixStages start) world).run.1 = some input ∧
        (run (stage.runFrom input) world).run.1 = some output ∧
        (run (stage.runFrom input) world).run.2.Sublist (run (runVerifierStages stages start) world).run.2
    visited before (leftHalf.stage .helper .source) ∧
    visited (before ++ [leftHalf.stage .helper .source] ++ between) (rightHalf.stage .helper .source) ∧
    visited (before ++ [leftHalf.stage .helper .source] ++ between ++
      [rightHalf.stage .helper .source] ++ beforeFinal) (finalLookup.stage .finalHelper .finalSource) := by
  intro stages visited
  have atBoundary (earlier later : List VerifierStage) (stage : VerifierStage)
      (whole : stages = earlier ++ [stage] ++ later) : visited earlier stage := by
    obtain ⟨index, indexEq, found⟩ := stage_at_boundary earlier later stage
    have accepted' : (run (runVerifierStages (earlier ++ [stage] ++ later) start) world).run.1 = some returned := by
      rw [← whole]
      exact accepted
    obtain ⟨input, output, entered, success, logged⟩ :=
      runVerifierStages_stageLog (earlier ++ [stage] ++ later) start world returned accepted' index
    rw [found] at success logged
    have prefixEq : (earlier ++ [stage] ++ later).take index.val = earlier := by
      rw [indexEq, List.append_assoc, List.take_append_of_le_length (Nat.le_refl earlier.length), List.take_length]
    rw [prefixEq] at entered
    rw [← whole] at logged
    exact ⟨input, output, entered, success, logged⟩
  refine ⟨atBoundary before
    (between ++ [rightHalf.stage .helper .source] ++ beforeFinal ++ [finalLookup.stage .finalHelper .finalSource] ++ afterFinal)
    _ ?_, ?_, ?_⟩
  · simp only [stages, comparisonStages, List.append_assoc]
  · apply atBoundary _ (beforeFinal ++ [finalLookup.stage .finalHelper .finalSource] ++ afterFinal)
    simp only [stages, comparisonStages, List.append_assoc]
  · apply atBoundary _ afterFinal
    rfl

/-- A mismatch witness names the input reached by the specified prefix. -/
def ComparisonMismatchAtPrefix {A : Type} (program : Program A) (world : World)
    (call : Invocation) (start : Transcript) (earlier : List VerifierStage) (profile dummy : Digest)
    (helperRole role : NativeBrakedownCalibration.Role)
    (isHelper : helperRole = .helper ∨ helperRole = .finalHelper) (isSource : role = .source ∨ role = .finalSource) : Prop :=
  ∃ input,
    (run (runVerifierStages earlier start) world).run.1 = some input ∧
    input.profile = profile ∧ ComparisonCallFits call input world helperRole role ∧
    (TerminalSourceMismatch program world call.params call.helper call.registry call.data input
        call.helpers.length role isSource dummy ∨
      call.terminalHelperMismatch program world input helperRole isHelper dummy)

section

local instance : DecidableEq Digest := NativeGoldColumnAuthentication.digestDecidableEq

/-- The representative comparison schedule transports each terminal
mismatch into the enclosing accepted trace. -/
theorem comparisonStages_classify {A : Type} (program : Program A) (world : World)
    (before between beforeFinal afterFinal : List VerifierStage)
    (leftHalf rightHalf finalLookup : Invocation) (start returned : Transcript) (profile dummy : Digest)
    (safe : CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2) :
    let stages := comparisonStages before between beforeFinal afterFinal leftHalf rightHalf finalLookup
    (run (runVerifierStages stages start) world).run.1 = some returned →
    (run (runVerifierStages stages start) world).run.2.Sublist (run program world).run.2 →
    (ComparisonMismatchAtPrefix program world leftHalf start before profile dummy .helper .source (Or.inl rfl) (Or.inl rfl) ∨
      ComparisonMismatchAtPrefix program world rightHalf start (before ++ [leftHalf.stage .helper .source] ++ between)
        profile dummy .helper .source (Or.inl rfl) (Or.inl rfl) ∨
      ComparisonMismatchAtPrefix program world finalLookup start (before ++ [leftHalf.stage .helper .source] ++ between ++
        [rightHalf.stage .helper .source] ++ beforeFinal) profile dummy .finalHelper .finalSource (Or.inr rfl) (Or.inr rfl)) →
    SourceOpeningFailure program world profile dummy .source ∨
      SourceOpeningFailure program world profile dummy .finalSource ∨
      NativeBabyBearLookupTerminal.HelperOpeningFailure program world profile dummy := by
  intro stages accepted included mismatch
  have applyCall (call : Invocation) (earlier : List VerifierStage)
      (helperRole role : NativeBrakedownCalibration.Role)
      (isHelper : helperRole = .helper ∨ helperRole = .finalHelper) (isSource : role = .source ∨ role = .finalSource)
      (visited : ∃ input output,
        (run (runVerifierStages earlier start) world).run.1 = some input ∧
        (run ((call.stage helperRole role).runFrom input) world).run.1 = some output ∧
        (run ((call.stage helperRole role).runFrom input) world).run.2.Sublist (run (runVerifierStages stages start) world).run.2)
      (bad : ComparisonMismatchAtPrefix program world call start earlier profile dummy helperRole role isHelper isSource) :
      SourceOpeningFailure program world profile dummy .source ∨
        SourceOpeningFailure program world profile dummy .finalSource ∨
        NativeBabyBearLookupTerminal.HelperOpeningFailure program world profile dummy := by
    obtain ⟨input, output, entered, opened, trace⟩ := visited
    obtain ⟨witnessInput, prefixRun, profileEq, fits, wrong⟩ := bad
    have same := Option.some.inj (prefixRun.symm.trans entered)
    subst witnessInput
    have failure := call.call_comparison_failure program helperRole role isHelper isSource dummy input world
      fits.framed fits.preflight fits.grouped fits.flat fits.opening output opened (trace.trans included)
      fits.helperPadding fits.built fits.widthEq fits.leftEq fits.blocksEq fits.power fits.quota
      fits.sourcePadding fits.dimensions fits.calibrated wrong safe
    rwa [profileEq] at failure
  obtain ⟨leftCall, rightCall, finalCall⟩ := comparisonStages_accepted_calls before between beforeFinal
    afterFinal leftHalf rightHalf finalLookup start returned world accepted
  rcases mismatch with leftBad | rightBad | finalBad
  · exact applyCall leftHalf before .helper .source (Or.inl rfl) (Or.inl rfl) leftCall leftBad
  · exact applyCall rightHalf _ .helper .source (Or.inl rfl) (Or.inl rfl) rightCall rightBad
  · exact applyCall finalLookup _ .finalHelper .finalSource (Or.inr rfl) (Or.inr rfl) finalCall finalBad

end

open ClosedByteMachineBabyBearFieldWork (rate roleRate) in
theorem comparisonStages_shared_rate (work fields : ENNReal) (indices : ℕ)
    (initial : 4 ≤ work)
    (fieldCap : fields ≤ (4 * roleRate .helper + 9 * roleRate .source) +
      (4 * roleRate .helper + 9 * roleRate .source) + (7 * roleRate .finalHelper + 15 * roleRate .finalSource))
    (indexCap : indices ≤ 33) :
    (1 / (2 : ENNReal)^142) * work + (rate * work + fields) +
      (1 / (2 : ENNReal)^141) * (work + indices) +
      (1 / (2 : ENNReal)^141) * (work + indices) ≤ (1 / (2 : ENNReal)^134) * work := by
  let column : ENNReal := 1 / (2 : ENNReal)^141
  let receipt : ENNReal := 1 / (2 : ENNReal)^142
  let blind := 4 * roleRate .helper + 9 * roleRate .source
  let final := 7 * roleRate .finalHelper + 15 * roleRate .finalSource
  have price : (33 : ENNReal) * column ≤ 8 * rate := by
    have exactRate : (33 : NNReal) * (1 / 2^141) ≤ 8 * (1 / 2^137) := by
      rw [← NNReal.coe_le_coe]
      push_cast
      norm_num
    simpa only [column, rate, ENNReal.coe_mul, ENNReal.coe_ofNat, ENNReal.coe_one, ENNReal.coe_pow,
      ENNReal.coe_div (by positivity : (2 : NNReal)^141 ≠ 0),
      ENNReal.coe_div (by positivity : (2 : NNReal)^137 ≠ 0)] using ENNReal.coe_le_coe.mpr exactRate
  have paid : (33 : ENNReal) * column ≤ 2 * rate * work := by
    calc
      _ ≤ 8 * rate := price
      _ = 2 * rate * 4 := by ring
      _ ≤ _ := mul_le_mul' le_rfl initial
  have bounded : (indices : ENNReal) ≤ 33 := Nat.cast_le.mpr indexCap
  calc
    _ ≤ receipt * work + (rate * work + (blind + blind + final)) +
        column * (work + 33) + column * (work + 33) :=
      add_le_add (add_le_add (add_le_add le_rfl (add_le_add le_rfl fieldCap))
        (mul_le_mul' le_rfl (add_le_add le_rfl bounded))) (mul_le_mul' le_rfl (add_le_add le_rfl bounded))
    _ = receipt * work + (rate * work + (blind + blind + final)) +
        column * (work + 33) + column * work + 33 * column := by ring
    _ ≤ receipt * work + (rate * work + (blind + blind + final)) +
        column * (work + 33) + column * work + 2 * rate * work := add_le_add le_rfl paid
    _ ≤ (receipt * work + (rate * work + blind) + column * (work + 9)) +
        (receipt * work + (rate * work + blind) + column * (work + 9)) +
        (receipt * work + (rate * work + final) + column * (work + 15)) := by
      calc
        _ ≤ (receipt * work + (rate * work + (blind + blind + final)) +
            column * (work + 33) + column * work + 2 * rate * work) +
            (2 * receipt * work + column * work) := le_self_add
        _ = _ := by ring
    _ ≤ _ := representative_source_mismatch_sum_le work initial


open ClosedByteMachineBabyBearFieldWork (rate roleRate) in
/-- Retain the surrounding stages' charges in the shared comparison
bound. Each sparse-column role pays for those additional index keys. -/
theorem comparisonStages_shared_rate_with_extra (work fields extraFields : ENNReal) (indices extraIndices : ℕ)
    (initial : 4 ≤ work)
    (fieldCap : fields ≤ (4 * roleRate .helper + 9 * roleRate .source) +
      (4 * roleRate .helper + 9 * roleRate .source) + (7 * roleRate .finalHelper + 15 * roleRate .finalSource) +
      extraFields)
    (indexCap : indices ≤ 33 + extraIndices) :
    (1 / (2 : ENNReal)^142) * work + (rate * work + fields) +
      (1 / (2 : ENNReal)^141) * (work + indices) +
      (1 / (2 : ENNReal)^141) * (work + indices) ≤
      (1 / (2 : ENNReal)^134) * work + (extraFields + 2 * (1 / (2 : ENNReal)^141) * extraIndices) := by
  let comparison := (4 * roleRate .helper + 9 * roleRate .source) +
    (4 * roleRate .helper + 9 * roleRate .source) + (7 * roleRate .finalHelper + 15 * roleRate .finalSource)
  let cost := fun (field : ENNReal) (index : ℕ) =>
    (1 / (2 : ENNReal)^142) * work + (rate * work + field) +
      (1 / (2 : ENNReal)^141) * (work + index) + (1 / (2 : ENNReal)^141) * (work + index)
  let extra := extraFields + 2 * (1 / (2 : ENNReal)^141) * extraIndices
  have columns : (1 / (2 : ENNReal)^141) * (work + indices) ≤
      (1 / (2 : ENNReal)^141) * (work + ((33 + extraIndices : ℕ) : ENNReal)) :=
    mul_le_mul' le_rfl (add_le_add le_rfl (Nat.cast_le.mpr indexCap))
  calc
    cost fields indices ≤ cost (comparison + extraFields) (33 + extraIndices) :=
      add_le_add (add_le_add (add_le_add le_rfl (add_le_add le_rfl fieldCap)) columns) columns
    _ = cost comparison 33 + extra := by
      dsimp only [cost, extra]
      simp only [Nat.cast_add, Nat.cast_ofNat]
      ring
    _ ≤ _ := add_le_add (comparisonStages_shared_rate work comparison 33 initial le_rfl le_rfl) le_rfl


open MeasureTheory ProbabilityTheory in
open ClosedByteMachine (Instruction State Tape take initialise) in
open InputIndexedOracle (law) in
open ClosedByteMachineBabyBearFieldWork (OpeningKeyBudget) in
/-- Charge classified helper mismatches in the composed accepting trace. -/
theorem helper_mismatch_le_work {A : Type} (code : List Instruction) (publicData : Input)
    (privateData : Tape → Input) (fuel : ℕ) (verify : State → Program A)
    (profile dummy : Digest) (fieldBudget : ENNReal) (indexBudget : ℕ) (mismatch : Set World)
    (fieldCovered : ∀ world, OpeningKeyBudget profile
      (verify (run (take code publicData fuel (initialise code privateData)) world).run.1) world fieldBudget)
    (indexCovered : ∀ world, NativeBabyBearSingleIndexCut.ColumnKeyBudget
      (verify (run (take code publicData fuel (initialise code privateData)) world).run.1) world indexBudget)
    (fails : ∀ world ∈ mismatch, let attacker := take code publicData fuel (initialise code privateData)
      NativeBabyBearSingleIndexCut.FieldBeforeIndex profile (run (verify (run attacker world).run.1) world).run.2 ∧
      NativeBabyBearLookupTerminal.HelperOpeningFailure (OracleProgram.bind attacker verify) world profile dummy) :
    let work := ClosedByteMachineWork.expectedWork code publicData privateData
    law mismatch ≤ (1 / (2 : ENNReal)^142) * work +
      (ClosedByteMachineBabyBearFieldWork.rate * work + fieldBudget) +
      ((1 / (2 : ENNReal)^141) + (1 / (2 : ENNReal)^141)) * (work + indexBudget) := by
  intro work
  let attacker := take code publicData fuel (initialise code privateData)
  let program := OracleProgram.bind attacker verify
  let receipt : Set World := {world | ∃ input quote,
    ∃ first : ProgramFirstStreamRead.First program world input,
      NativeBabyBearSingleIndexCut.parseColumnQuote input = some quote ∧
      CausalStreamExposure.seen (OracleProgram.runPrefix first.position program world).run.2
        (quote.field.phase profile).pending.input = false ∧
      NativeBabyBearSingleIndexCut.FieldBeforeIndex profile (run (verify (run attacker world).run.1) world).run.2 ∧
      NativeBabyBearBatchRoot.receiptQuoteEvent
        (NativeBabyBearSingleIndexCut.selectReceiptQuote OracleProgramMachine.step profile)
        (OracleProgram.runPrefix first.position program world).run world}
  let field : Set World := {world | ∃ position, event dummy OracleProgramMachine.step
    (fromRequest dummy (verifierCandidateUsing (decodeOpeningFieldRequest profile)))
    (OracleProgram.runPrefix position program world).run world}
  let columns : Set World := {world | ∃ position,
    NativeBabyBearSingleIndexCut.columnEventAt program profile dummy position world} ∪
    {world | ∃ position, NativeBabyBearSingleIndexCut.sparseColumnEventAt program profile dummy position world}
  have receiptBound : law receipt ≤ (1 / (2 : ENNReal)^142) * work := by
    refine (measure_mono ?_).trans (NativeBabyBearSingleIndexCut.ordered_early_receipt_le_work
      code publicData privateData verify profile)
    rintro world ⟨input, quote, first, parsed, unseen, ordered, early⟩
    exact ⟨fuel, input, quote, first, parsed, unseen, ordered, early⟩
  have fieldBound : law field ≤ ClosedByteMachineBabyBearFieldWork.rate * work + fieldBudget :=
    ClosedByteMachineBabyBearFieldWork.composed_opening_lifetime_le_work_add_budget code publicData privateData
      fuel verify dummy profile fieldBudget fieldCovered
  have columnBound : law columns ≤ ((1 / (2 : ENNReal)^141) + (1 / (2 : ENNReal)^141)) *
      (work + indexBudget) :=
    NativeBabyBearSingleIndexCut.column_or_sparse_lifetime_le_stage_budget code publicData privateData
      fuel verify profile dummy indexBudget indexCovered
  refine (measure_mono (t := receipt ∪ field ∪ columns) ?_).trans
    ((measure_union_le _ _).trans (add_le_add
      ((measure_union_le _ _).trans (add_le_add receiptBound fieldBound)) columnBound))
  intro world member
  obtain ⟨ordered, early | proximal | far | sparse⟩ := fails world member
  · obtain ⟨input, quote, first, parsed, unseen, witnessed⟩ := early
    exact Or.inl (Or.inl ⟨input, quote, first, parsed, unseen, ordered, witnessed⟩)
  · exact Or.inl (Or.inr proximal)
  · exact Or.inr (Or.inl far)
  · exact Or.inr (Or.inr sparse)


open MeasureTheory ProbabilityTheory in
open ClosedByteMachine (Instruction State Tape take initialise) in
open InputIndexedOracle (law) in
open ClosedByteMachineBabyBearFieldWork (OpeningKeyBudget) in
/-- Both kinds of comparison mismatch use the same field event and
the same weighted field budget. The two index parsers keep their own charges. -/
theorem comparison_mismatch_le_work {A : Type} (code : List Instruction) (publicData : Input)
    (privateData : Tape → Input) (fuel : ℕ) (verify : State → Program A)
    (profile dummy : Digest) (fieldBudget : ENNReal) (batchBudget singleBudget : ℕ) (mismatch : Set World)
    (fieldCovered : ∀ world, OpeningKeyBudget profile
      (verify (run (take code publicData fuel (initialise code privateData)) world).run.1) world fieldBudget)
    (batchCovered : ∀ world, NativeBabyBearBatchIndexKey.KeyBudget
      (verify (run (take code publicData fuel (initialise code privateData)) world).run.1) world batchBudget)
    (singleCovered : ∀ world, NativeBabyBearSingleIndexCut.ColumnKeyBudget
      (verify (run (take code publicData fuel (initialise code privateData)) world).run.1) world singleBudget)
    (fails : ∀ world ∈ mismatch, let attacker := take code publicData fuel (initialise code privateData)
      let program := OracleProgram.bind attacker verify
      let verifierLog := (run (verify (run attacker world).run.1) world).run.2
      NativeBabyBearBatchIndexKey.FieldBeforeIndex verifierLog ∧
      NativeBabyBearSingleIndexCut.FieldBeforeIndex profile verifierLog ∧
      (SourceOpeningFailure program world profile dummy .source ∨
        SourceOpeningFailure program world profile dummy .finalSource ∨
        NativeBabyBearLookupTerminal.HelperOpeningFailure program world profile dummy)) :
    let work := ClosedByteMachineWork.expectedWork code publicData privateData
    law mismatch ≤
      ((1 / (2 : ENNReal)^142) * work + (ClosedByteMachineBabyBearFieldWork.rate * work + fieldBudget) +
        (1 / (2 : ENNReal)^141) * (work + batchBudget) +
        (1 / (2 : ENNReal)^141) * (work + batchBudget)) +
      ((1 / (2 : ENNReal)^142) * work +
        ((1 / (2 : ENNReal)^141) + (1 / (2 : ENNReal)^141)) * (work + singleBudget)) := by
  intro work
  let attacker := take code publicData fuel (initialise code privateData)
  let program := OracleProgram.bind attacker verify
  let sources : Set World := {world | world ∈ mismatch ∧
    (SourceOpeningFailure program world profile dummy .source ∨
      SourceOpeningFailure program world profile dummy .finalSource)}
  let receipts : Set World := {world | ∃ input quote,
    ∃ first : ProgramFirstStreamRead.First program world input,
      NativeBabyBearSingleIndexCut.parseColumnQuote input = some quote ∧
      CausalStreamExposure.seen (OracleProgram.runPrefix first.position program world).run.2
        (quote.field.phase profile).pending.input = false ∧
      NativeBabyBearSingleIndexCut.FieldBeforeIndex profile (run (verify (run attacker world).run.1) world).run.2 ∧
      NativeBabyBearBatchRoot.receiptQuoteEvent
        (NativeBabyBearSingleIndexCut.selectReceiptQuote OracleProgramMachine.step profile)
        (OracleProgram.runPrefix first.position program world).run world}
  let columns : Set World := {world | ∃ position,
    NativeBabyBearSingleIndexCut.columnEventAt program profile dummy position world} ∪
    {world | ∃ position, NativeBabyBearSingleIndexCut.sparseColumnEventAt program profile dummy position world}
  have sourceBound := mixed_source_mismatch_le_work code publicData privateData fuel verify profile dummy fieldBudget
    batchBudget sources fieldCovered batchCovered (fun world hit => ⟨(fails world hit.1).1, hit.2⟩)
  have receiptBound : law receipts ≤ (1 / (2 : ENNReal)^142) * work := by
    refine (measure_mono ?_).trans (NativeBabyBearSingleIndexCut.ordered_early_receipt_le_work
      code publicData privateData verify profile)
    rintro world ⟨input, quote, first, parsed, unseen, ordered, early⟩
    exact ⟨fuel, input, quote, first, parsed, unseen, ordered, early⟩
  have columnBound : law columns ≤ ((1 / (2 : ENNReal)^141) + (1 / (2 : ENNReal)^141)) *
      (work + singleBudget) :=
    NativeBabyBearSingleIndexCut.column_or_sparse_lifetime_le_stage_budget code publicData privateData
      fuel verify profile dummy singleBudget singleCovered
  refine (measure_mono (t := sources ∪ (receipts ∪ columns)) ?_).trans
    ((measure_union_le _ _).trans (add_le_add sourceBound
      ((measure_union_le _ _).trans (add_le_add receiptBound columnBound))))
  intro world member
  obtain ⟨_, ordered, source | final | early | field | far | sparse⟩ := fails world member
  · exact Or.inl ⟨member, Or.inl source⟩
  · exact Or.inl ⟨member, Or.inr final⟩
  · obtain ⟨input, quote, first, parsed, unseen, witnessed⟩ := early
    exact Or.inr (Or.inl ⟨input, quote, first, parsed, unseen, ordered, witnessed⟩)
  · exact Or.inl ⟨member, Or.inl (Or.inr (Or.inl field))⟩
  · exact Or.inr (Or.inr (Or.inl far))
  · exact Or.inr (Or.inr (Or.inr sparse))


open ClosedByteMachineBabyBearFieldWork (rate roleRate) in
/-- The calibrated comparison allowance includes both source and
helper failures. The surrounding stages retain their own charges. -/
theorem comparison_mismatch_rate (work fields extraFields : ENNReal)
    (batchKeys singleKeys extraBatch extraSingle : ℕ) (initial : 4 ≤ work)
    (fieldCap : fields ≤ (4 * roleRate .helper + 9 * roleRate .source) +
      (4 * roleRate .helper + 9 * roleRate .source) + (7 * roleRate .finalHelper + 15 * roleRate .finalSource) +
      extraFields)
    (batchCap : batchKeys ≤ 33 + extraBatch) (singleCap : singleKeys ≤ 15 + extraSingle) :
    ((1 / (2 : ENNReal)^142) * work + (rate * work + fields) +
      (1 / (2 : ENNReal)^141) * (work + batchKeys) +
      (1 / (2 : ENNReal)^141) * (work + batchKeys)) +
    ((1 / (2 : ENNReal)^142) * work + ((1 / (2 : ENNReal)^141) + (1 / (2 : ENNReal)^141)) *
      (work + singleKeys)) ≤
      (1 / (2 : ENNReal)^133) * work +
        (extraFields + 2 * (1 / (2 : ENNReal)^141) * extraBatch +
          2 * (1 / (2 : ENNReal)^141) * extraSingle) := by
  let r : ENNReal := 1 / 2^142
  let c : ENNReal := 1 / 2^141
  have paid : (15 : ENNReal) ≤ 4 * work := calc
    _ ≤ 4 * 4 := by norm_num
    _ ≤ _ := mul_le_mul' le_rfl initial
  have helperRate : r + 10 * c ≤ rate := by
    have exactRate : (1 : NNReal) / 2^142 + 10 * (1 / 2^141) ≤ 1 / 2^137 := by
      rw [← NNReal.coe_le_coe]
      push_cast
      norm_num
    simpa only [r, c, rate, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat,
      ENNReal.coe_one, ENNReal.coe_div (by positivity : (2 : NNReal)^142 ≠ 0),
      ENNReal.coe_div (by positivity : (2 : NNReal)^141 ≠ 0),
      ENNReal.coe_div (by positivity : (2 : NNReal)^137 ≠ 0)] using ENNReal.coe_le_coe.mpr exactRate
  have helperBound : r * work + (c + c) * (work + singleKeys) ≤ rate * work + 2 * c * extraSingle := by
    have keyCap : (singleKeys : ENNReal) ≤ 15 + extraSingle := by
      simpa only [Nat.cast_add, Nat.cast_ofNat] using
        (Nat.cast_le.mpr singleCap : (singleKeys : ENNReal) ≤ ↑(15 + extraSingle))
    calc
      _ ≤ r * work + (c + c) * (work + (15 + extraSingle)) :=
        add_le_add le_rfl (mul_le_mul' le_rfl (add_le_add le_rfl keyCap))
      _ ≤ r * work + (c + c) * (work + (4 * work + extraSingle)) :=
        add_le_add le_rfl (mul_le_mul' le_rfl (add_le_add le_rfl (add_le_add paid le_rfl)))
      _ = (r + 10 * c) * work + 2 * c * extraSingle := by ring
      _ ≤ _ := add_le_add (mul_le_mul' helperRate le_rfl) le_rfl
  have sumRate : (1 / (2 : ENNReal)^134) + rate ≤ 1 / (2 : ENNReal)^133 := by
    have exactRate : (1 : NNReal) / 2^134 + 1 / 2^137 ≤ 1 / 2^133 := by
      rw [← NNReal.coe_le_coe]
      push_cast
      norm_num
    simpa only [rate, ENNReal.coe_add, ENNReal.coe_pow, ENNReal.coe_ofNat, ENNReal.coe_one,
      ENNReal.coe_div (by positivity : (2 : NNReal)^134 ≠ 0),
      ENNReal.coe_div (by positivity : (2 : NNReal)^137 ≠ 0),
      ENNReal.coe_div (by positivity : (2 : NNReal)^133 ≠ 0)] using ENNReal.coe_le_coe.mpr exactRate
  have combined := add_le_add (comparisonStages_shared_rate_with_extra work fields extraFields batchKeys extraBatch
    initial fieldCap batchCap) helperBound
  refine combined.trans ?_
  calc
    _ = ((1 / (2 : ENNReal)^134) + rate) * work +
      (extraFields + 2 * c * extraBatch + 2 * c * extraSingle) := by ring
    _ ≤ _ := add_le_add (mul_le_mul' sumRate le_rfl) le_rfl


open MeasureTheory ProbabilityTheory in
open ClosedByteMachine (Instruction State Tape take initialise) in
open InputIndexedOracle (law) in
open ClosedByteMachineBabyBearFieldWork (OpeningKeyBudget roleRate) in
/-- A comparison failure in the accepted transcript-threaded schedule
is charged using the shared field budget and the two index budgets. -/
theorem runVerifierStages_comparison_mismatch_le_work (code : List Instruction) (publicData : Input)
    (privateData : Tape → Input) (fuel : ℕ) (schedule : ClosedByteMachine.State → List VerifierStage)
    (start : ClosedByteMachine.State → Transcript) (profile dummy : Digest)
    (extraFields : ENNReal) (extraBatch extraSingle : ℕ) (mismatch : Set World)
    (covered : ∀ world,
      let attacker := take code publicData fuel (initialise code privateData)
      let state := (run attacker world).run.1
      let stages := schedule state
      let valid := fun input : Transcript => NativeTranscriptFraming.Framed input ∧ input.profile = profile
      valid (start state) ∧
      (stages.map VerifierStage.fieldBudget).sum ≤ (4 * roleRate .helper + 9 * roleRate .source) +
        (4 * roleRate .helper + 9 * roleRate .source) + (7 * roleRate .finalHelper + 15 * roleRate .finalSource) + extraFields ∧
      (stages.map VerifierStage.indexBudget).sum ≤ 33 + extraBatch ∧
      (stages.map VerifierStage.columnBudget).sum ≤ 15 + extraSingle ∧
      (∀ stage ∈ stages, ∀ input, valid input →
        OpeningKeyBudget profile (stage.runFrom input) world stage.fieldBudget ∧
        NativeBabyBearBatchIndexKey.KeyBudget (stage.runFrom input) world stage.indexBudget ∧
        NativeBabyBearSingleIndexCut.ColumnKeyBudget (stage.runFrom input) world stage.columnBudget ∧
        (∀ returned, (run (stage.runFrom input) world).run.1 = some returned →
          valid returned ∧ NativeBabyBearBatchIndexKey.FieldBeforeIndex (run (stage.runFrom input) world).run.2 ∧
          NativeBabyBearSingleIndexCut.FieldBeforeIndex profile (run (stage.runFrom input) world).run.2)))
    (fails : ∀ world ∈ mismatch,
      let attacker := take code publicData fuel (initialise code privateData)
      let program := bind attacker (fun state => runVerifierStages (schedule state) (start state))
      (∃ returned : Transcript, (run program world).run.1 = some returned) ∧
        (SourceOpeningFailure program world profile dummy .source ∨
          SourceOpeningFailure program world profile dummy .finalSource ∨
          NativeBabyBearLookupTerminal.HelperOpeningFailure program world profile dummy)) :
    let work := ClosedByteMachineWork.expectedWork code publicData privateData
    law mismatch ≤ (1 / (2 : ENNReal)^133) * work +
      (extraFields + 2 * (1 / (2 : ENNReal)^141) * extraBatch +
        2 * (1 / (2 : ENNReal)^141) * extraSingle) := by
  intro work
  let attacker := take code publicData fuel (initialise code privateData)
  let verifier := fun state => runVerifierStages (schedule state) (start state)
  let fields := (4 * roleRate .helper + 9 * roleRate .source) +
    (4 * roleRate .helper + 9 * roleRate .source) + (7 * roleRate .finalHelper + 15 * roleRate .finalSource) + extraFields
  have batches (world : World) :=
    runVerifierStages_coverage (schedule (run attacker world).run.1) (start (run attacker world).run.1)
      world profile _ (covered world).1 (fun stage member input valid => by
        obtain ⟨field, index, _, ordered⟩ := (covered world).2.2.2.2 stage member input valid
        exact ⟨field, index, fun returned accepted => by
          obtain ⟨validOut, batchOrder, _⟩ := ordered returned accepted
          exact ⟨validOut, batchOrder⟩⟩)
  have singles (world : World) :=
    runVerifierStages_singleCoverage (schedule (run attacker world).run.1) (start (run attacker world).run.1)
      world profile _ (covered world).1 (fun stage member input valid => by
        obtain ⟨_, _, column, ordered⟩ := (covered world).2.2.2.2 stage member input valid
        exact ⟨column, fun returned accepted => by
          obtain ⟨validOut, _, singleOrder⟩ := ordered returned accepted
          exact ⟨validOut, singleOrder⟩⟩)
  refine (comparison_mismatch_le_work code publicData privateData fuel verifier profile dummy fields
    (33 + extraBatch) (15 + extraSingle) mismatch ?_ ?_ ?_ ?_).trans
    (comparison_mismatch_rate work fields extraFields (33 + extraBatch) (15 + extraSingle) extraBatch extraSingle
      (ClosedByteMachineWork.four_le_expectedWork code publicData privateData) le_rfl le_rfl le_rfl)
  · intro world
    obtain ⟨keys, weight, selected⟩ := (batches world).1
    exact ⟨keys, weight.trans (covered world).2.1, selected⟩
  · intro world
    obtain ⟨keys, count, selected⟩ := (batches world).2.1
    exact ⟨keys, count.trans (covered world).2.2.1, selected⟩
  · intro world
    obtain ⟨keys, count, selected⟩ := (singles world).1
    exact ⟨keys, count.trans (covered world).2.2.2.1, selected⟩
  · intro world hit
    obtain ⟨⟨returned, accepted⟩, failed⟩ := fails world hit
    change (run (OracleProgram.bind attacker verifier) world).run.1 = some returned at accepted
    rw [OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
    exact ⟨((batches world).2.2 returned accepted).2, (singles world).2 returned accepted, failed⟩


/-- The three registered comparisons and the native work around them. -/
structure ComparisonSchedule where
  before : List VerifierStage
  between : List VerifierStage
  beforeFinal : List VerifierStage
  afterFinal : List VerifierStage
  leftHalf : Invocation
  rightHalf : Invocation
  finalLookup : Invocation

def ComparisonSchedule.stages (schedule : ComparisonSchedule) : List VerifierStage :=
  comparisonStages schedule.before schedule.between schedule.beforeFinal schedule.afterFinal
    schedule.leftHalf schedule.rightHalf schedule.finalLookup

def ComparisonSchedule.otherStages (schedule : ComparisonSchedule) : List VerifierStage :=
  schedule.before ++ schedule.between ++ schedule.beforeFinal ++ schedule.afterFinal

/-- The registered comparisons contribute at most 189 keys, even if
a later stage rejects. Other stages have their own explicit budget. -/
theorem ComparisonSchedule.scalarCoverage (schedule : ComparisonSchedule) (start : Transcript)
    (world : World) (extra : ℕ) (framed : NativeTranscriptFraming.Framed start)
    (otherCap : (schedule.otherStages.map VerifierStage.scalarBudget).sum ≤ extra)
    (other : ∀ stage ∈ schedule.otherStages, ∀ input, NativeTranscriptFraming.Framed input →
      stage.ScalarCovered input world)
    (left : ∀ input, NativeTranscriptFraming.Framed input →
      (schedule.leftHalf.stage .helper .source).ScalarCovered input world)
    (right : ∀ input, NativeTranscriptFraming.Framed input →
      (schedule.rightHalf.stage .helper .source).ScalarCovered input world)
    (final : ∀ input, NativeTranscriptFraming.Framed input →
      (schedule.finalLookup.stage .finalHelper .finalSource).ScalarCovered input world) :
    ScalarKeyBudget (runVerifierStages schedule.stages start) world (189 + extra) := by
  have stagesCovered : ∀ stage ∈ schedule.stages, ∀ input, NativeTranscriptFraming.Framed input →
      stage.ScalarCovered input world := by
    intro stage member input valid
    simp only [ComparisonSchedule.stages, comparisonStages, List.append_assoc,
      List.mem_append, List.mem_singleton] at member
    rcases member with before | rfl | between | rfl | beforeFinal | rfl | afterFinal
    · exact other stage (by simp [ComparisonSchedule.otherStages, before]) input valid
    · exact left input valid
    · exact other stage (by simp [ComparisonSchedule.otherStages, between]) input valid
    · exact right input valid
    · exact other stage (by simp [ComparisonSchedule.otherStages, beforeFinal]) input valid
    · exact final input valid
    · exact other stage (by simp [ComparisonSchedule.otherStages, afterFinal]) input valid
  refine ScalarKeyBudget.weaken (runVerifierStages_scalarCoverage schedule.stages start world framed stagesCovered) ?_
  simp only [ComparisonSchedule.otherStages, List.map_append, List.sum_append] at otherCap
  simp only [ComparisonSchedule.stages, comparisonStages, List.map_append, List.sum_append,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Invocation.stage]
  have leftCap := Nat.min_le_right schedule.leftHalf.params.dimension.val 63
  have rightCap := Nat.min_le_right schedule.rightHalf.params.dimension.val 63
  have finalCap := Nat.min_le_right schedule.finalLookup.params.dimension.val 63
  omega

open MeasureTheory ProbabilityTheory in
open ClosedByteMachine (Instruction State Tape take initialise) in
open InputIndexedOracle (law) in
/-- Charge the good scalar-healing event against the actual sequence of
comparison verifier stages chosen at attacker handoff. -/
theorem comparisonSchedule_scalar_healing_le_work (code : List Instruction) (publicData : Input)
    (privateData : Tape → Input) (fuel : ℕ) (chooseSchedule : State → ComparisonSchedule)
    (start : State → Transcript) (params : Parameters) (geometry : ScalarHealingGeometry params)
    (dummy : Digest) (extra : ℕ)
    (covered : ∀ world,
      let state := (run (take code publicData fuel (initialise code privateData)) world).run.1
      let schedule := chooseSchedule state
      NativeTranscriptFraming.Framed (start state) ∧
      (schedule.otherStages.map VerifierStage.scalarBudget).sum ≤ extra ∧
      (∀ stage ∈ schedule.otherStages, ∀ input, NativeTranscriptFraming.Framed input →
        stage.ScalarCovered input world) ∧
      (∀ input, NativeTranscriptFraming.Framed input →
        (schedule.leftHalf.stage .helper .source).ScalarCovered input world) ∧
      (∀ input, NativeTranscriptFraming.Framed input →
        (schedule.rightHalf.stage .helper .source).ScalarCovered input world) ∧
      (∀ input, NativeTranscriptFraming.Framed input →
        (schedule.finalLookup.stage .finalHelper .finalSource).ScalarCovered input world)) :
    let attacker := take code publicData fuel (initialise code privateData)
    let ambient := bind attacker (fun state => runVerifierStages (chooseSchedule state).stages (start state))
    law {world | ScalarHealingGood ambient world dummy ∧
      ∃ position input, Nonempty (ScalarHealingAt ambient world params geometry dummy position input)} ≤
      ((4 : ENNReal) / (NativeFields.babyBearModulus ^ 6 : ℕ)) *
        (ClosedByteMachineWork.expectedWork code publicData privateData + (189 + extra : ℕ)) := by
  apply scalar_healing_le_work code publicData privateData fuel (189 + extra)
  intro world
  obtain ⟨framed, others, coverage, left, right, final⟩ := covered world
  exact ComparisonSchedule.scalarCoverage _ _ world extra framed others coverage left right final

/-- The accepting mismatch event names a real prefix and comparison role. -/
def ComparisonSchedule.Mismatch {A : Type} (schedule : ComparisonSchedule) (program : Program A)
    (world : World) (start : Transcript) (profile dummy : Digest) : Prop :=
  ComparisonMismatchAtPrefix program world schedule.leftHalf start schedule.before profile dummy
      .helper .source (Or.inl rfl) (Or.inl rfl) ∨
  ComparisonMismatchAtPrefix program world schedule.rightHalf start
      (schedule.before ++ [schedule.leftHalf.stage .helper .source] ++ schedule.between)
      profile dummy .helper .source (Or.inl rfl) (Or.inl rfl) ∨
  ComparisonMismatchAtPrefix program world schedule.finalLookup start
      (schedule.before ++ [schedule.leftHalf.stage .helper .source] ++ schedule.between ++
        [schedule.rightHalf.stage .helper .source] ++ schedule.beforeFinal)
      profile dummy .finalHelper .finalSource (Or.inr rfl) (Or.inr rfl)

/-- The scalar dimensions checked for the scheduled source and helper roles. -/
structure ComparisonScalarSizes (call : Invocation) (helperRole sourceRole : NativeBrakedownCalibration.Role) where
  source : 3 + (left .babyBear sourceRole + (roleVariables .babyBear sourceRole - left .babyBear sourceRole)) =
    call.params.dimension.val
  helper : left .babyBear helperRole + (roleVariables .babyBear helperRole - left .babyBear helperRole) =
    call.params.dimension.val

def ComparisonScalarSizes.geometry {call : Invocation} {helperRole sourceRole : NativeBrakedownCalibration.Role}
    (sizes : ComparisonScalarSizes call helperRole sourceRole)
    (isHelper : helperRole = .helper ∨ helperRole = .finalHelper)
    (isSource : sourceRole = .source ∨ sourceRole = .finalSource) : ScalarHealingGeometry call.params :=
  ⟨sourceRole, helperRole, isSource, isHelper, sizes.source, sizes.helper⟩

structure ComparisonSchedule.ScalarSizes (schedule : ComparisonSchedule) where
  left : ComparisonScalarSizes schedule.leftHalf .helper .source
  right : ComparisonScalarSizes schedule.rightHalf .helper .source
  final : ComparisonScalarSizes schedule.finalLookup .finalHelper .finalSource

open NativeBabyBearScalarBatch (statementBytes roundMessages roundBytes) in
open NativeBabyBearLookupChild (forkedBytes) in
/-- The false claim and frame bounds refer to the transcript reached by
the actual preceding stages. -/
def ComparisonFalseScalarAtPrefix {A : Type} (program : Program A) (world : World)
    (call : Invocation) (start : Transcript) (earlier : List VerifierStage)
    (profile dummy : Digest) (geometry : ScalarHealingGeometry call.params) : Prop :=
  ∃ input,
    (run (runVerifierStages earlier start) world).run.1 = some input ∧
    input.profile = profile ∧
    ComparisonCallFits call input world geometry.helper geometry.source ∧
    (NativeRootMessage.encode call.data.roots.val call.data.roots.property).length < TranscriptFrame.lengthLimit ∧
    (∀ state ready,
      (run (prepare call.params call.helper call.registry call.data call.helpers.length input) world).run.1 = some state →
      (run (NativeBabyBearLookupPrelude.prepare call.params.dimension call.data.requests call.data.roots
        call.params.lookupFuel call.params.equalityFuel (forkedBytes call.data state.parent world)) world).run.1 =
          some ready → (statementBytes ready.statement).length < TranscriptFrame.lengthLimit) ∧
    (∀ index messages, roundMessages index call.data.proof = some messages →
      (roundBytes index messages).length < TranscriptFrame.lengthLimit) ∧
    call.FalseScalarClaim input program world geometry dummy

def ComparisonSchedule.FalseScalarClaim {A : Type} (schedule : ComparisonSchedule)
    (sizes : schedule.ScalarSizes) (program : Program A) (world : World) (start : Transcript)
    (profile dummy : Digest) : Prop :=
  ComparisonFalseScalarAtPrefix program world schedule.leftHalf start schedule.before profile dummy
      (sizes.left.geometry (Or.inl rfl) (Or.inl rfl)) ∨
  ComparisonFalseScalarAtPrefix program world schedule.rightHalf start
      (schedule.before ++ [schedule.leftHalf.stage .helper .source] ++ schedule.between) profile dummy
      (sizes.right.geometry (Or.inl rfl) (Or.inl rfl)) ∨
  ComparisonFalseScalarAtPrefix program world schedule.finalLookup start
      (schedule.before ++ [schedule.leftHalf.stage .helper .source] ++ schedule.between ++
        [schedule.rightHalf.stage .helper .source] ++ schedule.beforeFinal) profile dummy
      (sizes.final.geometry (Or.inr rfl) (Or.inr rfl))

def ComparisonSchedule.ScalarHealing {A : Type} (schedule : ComparisonSchedule)
    (sizes : schedule.ScalarSizes) (program : Program A) (world : World) (dummy : Digest) : Prop :=
  (∃ position input, Nonempty (ScalarHealingAt program world schedule.leftHalf.params
    (sizes.left.geometry (Or.inl rfl) (Or.inl rfl)) dummy position input)) ∨
  (∃ position input, Nonempty (ScalarHealingAt program world schedule.rightHalf.params
    (sizes.right.geometry (Or.inl rfl) (Or.inl rfl)) dummy position input)) ∨
  (∃ position input, Nonempty (ScalarHealingAt program world schedule.finalLookup.params
    (sizes.final.geometry (Or.inr rfl) (Or.inr rfl)) dummy position input))

/-- On good oracle histories, a false scalar claim in an accepted
comparison schedule forces either a terminal mismatch or scalar healing. -/
theorem ComparisonSchedule.mismatch_or_scalarHealing {A : Type} (schedule : ComparisonSchedule)
    (sizes : schedule.ScalarSizes) (program : Program A) (world : World)
    (start returned : Transcript) (profile dummy : Digest)
    (accepted : (run (runVerifierStages schedule.stages start) world).run.1 = some returned)
    (included : (run (runVerifierStages schedule.stages start) world).run.2.Sublist (run program world).run.2)
    (good : ScalarHealingGood program world dummy)
    (falseClaim : schedule.FalseScalarClaim sizes program world start profile dummy) :
    schedule.Mismatch program world start profile dummy ∨ schedule.ScalarHealing sizes program world dummy := by
  classical
  by_cases mismatch : schedule.Mismatch program world start profile dummy
  · exact Or.inl mismatch
  · apply Or.inr
    have handle (call : Invocation) (earlier : List VerifierStage)
        (helperRole sourceRole : NativeBrakedownCalibration.Role)
        (dimensions : ComparisonScalarSizes call helperRole sourceRole)
        (isHelper : helperRole = .helper ∨ helperRole = .finalHelper)
        (isSource : sourceRole = .source ∨ sourceRole = .finalSource)
        (visited : ∃ input output,
          (run (runVerifierStages earlier start) world).run.1 = some input ∧
          (run ((call.stage helperRole sourceRole).runFrom input) world).run.1 = some output ∧
          (run ((call.stage helperRole sourceRole).runFrom input) world).run.2.Sublist
            (run (runVerifierStages schedule.stages start) world).run.2)
        (embed : ComparisonMismatchAtPrefix program world call start earlier profile dummy helperRole sourceRole
          isHelper isSource → schedule.Mismatch program world start profile dummy)
        (bad : ComparisonFalseScalarAtPrefix program world call start earlier profile dummy
          (dimensions.geometry isHelper isSource)) :
        ∃ position input, Nonempty (ScalarHealingAt program world call.params
          (dimensions.geometry isHelper isSource) dummy position input) := by
      obtain ⟨input, output, entered, opened, trace⟩ := visited
      obtain ⟨claimedInput, claimedEntry, profileEq, frames, roots, statement, rounds, claim⟩ := bad
      have inputEq := Option.some.inj (claimedEntry.symm.trans entered)
      subst claimedInput
      exact call.scalarHealing_of_falseClaim input program world (dimensions.geometry isHelper isSource) dummy
        output opened (trace.trans included) claim good
        (fun wrong => mismatch (embed ⟨input, entered, profileEq, frames, Or.inl wrong⟩))
        (fun wrong => mismatch (embed ⟨input, entered, profileEq, frames, Or.inr wrong⟩))
        frames.framed frames.preflight frames.grouped frames.flat roots statement rounds
    obtain ⟨leftCall, rightCall, finalCall⟩ := comparisonStages_accepted_calls schedule.before schedule.between
      schedule.beforeFinal schedule.afterFinal schedule.leftHalf schedule.rightHalf schedule.finalLookup
      start returned world accepted
    rcases falseClaim with leftBad | rightBad | finalBad
    · exact Or.inl (handle _ _ _ _ sizes.left (Or.inl rfl) (Or.inl rfl) leftCall Or.inl leftBad)
    · exact Or.inr (Or.inl (handle _ _ _ _ sizes.right (Or.inl rfl) (Or.inl rfl) rightCall
        (fun wrong => Or.inr (Or.inl wrong)) rightBad))
    · exact Or.inr (Or.inr (handle _ _ _ _ sizes.final (Or.inr rfl) (Or.inr rfl) finalCall
        (fun wrong => Or.inr (Or.inr wrong)) finalBad))


private theorem ScalarHealingGeometry.eq_of_roles {params : Parameters}
    (left right : ScalarHealingGeometry params)
    (source : left.source = right.source) (helper : left.helper = right.helper) : left = right := by
  cases left
  cases right
  simp_all

private theorem scalarHealingAt_transport {A : Type} {program : Program A} {world : World}
    {p q : Parameters} {left : ScalarHealingGeometry p} {right : ScalarHealingGeometry q}
    {dummy : Digest} {position : ℕ} {input : Input}
    (params : p = q) (source : left.source = right.source) (helper : left.helper = right.helper)
    (witness : Nonempty (ScalarHealingAt program world p left dummy position input)) :
    Nonempty (ScalarHealingAt program world q right dummy position input) := by
  cases params
  rwa [← ScalarHealingGeometry.eq_of_roles left right source helper]

open MeasureTheory ProbabilityTheory in
open ClosedByteMachine (Instruction State Tape take initialise) in
open InputIndexedOracle (law) in
/-- With fixed registered parameters at each position, apply the
fixed-geometry first-read bound to each of the three comparison events. -/
theorem comparisonSchedule_good_healing_le_work (code : List Instruction) (publicData : Input)
    (privateData : Tape → Input) (fuel : ℕ) (chooseSchedule : State → ComparisonSchedule)
    (sizes : ∀ state, (chooseSchedule state).ScalarSizes)
    (start : State → Transcript) (dummy : Digest) (extra : ℕ)
    (leftParams rightParams finalParams : Parameters)
    (leftGeometry : ScalarHealingGeometry leftParams)
    (rightGeometry : ScalarHealingGeometry rightParams)
    (finalGeometry : ScalarHealingGeometry finalParams)
    (leftRoles : leftGeometry.source = .source ∧ leftGeometry.helper = .helper)
    (rightRoles : rightGeometry.source = .source ∧ rightGeometry.helper = .helper)
    (finalRoles : finalGeometry.source = .finalSource ∧ finalGeometry.helper = .finalHelper)
    (fixed : ∀ world,
      let state := (run (take code publicData fuel (initialise code privateData)) world).run.1
      let schedule := chooseSchedule state
      schedule.leftHalf.params = leftParams ∧ schedule.rightHalf.params = rightParams ∧
        schedule.finalLookup.params = finalParams)
    (covered : ∀ world,
      let state := (run (take code publicData fuel (initialise code privateData)) world).run.1
      ScalarKeyBudget (runVerifierStages (chooseSchedule state).stages (start state)) world (189 + extra)) :
    let attacker := take code publicData fuel (initialise code privateData)
    let ambient := bind attacker (fun state => runVerifierStages (chooseSchedule state).stages (start state))
    law {world |
      let state := (run attacker world).run.1
      ScalarHealingGood ambient world dummy ∧
        (chooseSchedule state).ScalarHealing (sizes state) ambient world dummy} ≤
      3 * (((4 : ENNReal) / (NativeFields.babyBearModulus ^ 6 : ℕ)) *
        (ClosedByteMachineWork.expectedWork code publicData privateData + (189 + extra : ℕ))) := by
  intro attacker ambient
  let verifier := fun state => runVerifierStages (chooseSchedule state).stages (start state)
  let event (p : Parameters) (g : ScalarHealingGeometry p) : Set World :=
    {world | ScalarHealingGood ambient world dummy ∧
      ∃ position input, Nonempty (ScalarHealingAt ambient world p g dummy position input)}
  let left := event leftParams leftGeometry
  let right := event rightParams rightGeometry
  let final := event finalParams finalGeometry
  let rate := ((4 : ENNReal) / (NativeFields.babyBearModulus ^ 6 : ℕ)) *
    (ClosedByteMachineWork.expectedWork code publicData privateData + (189 + extra : ℕ))
  have bound (p : Parameters) (g : ScalarHealingGeometry p) : law (event p g) ≤ rate :=
    scalar_healing_le_work code publicData privateData fuel (189 + extra) verifier p g dummy covered
  refine (measure_mono (t := left ∪ (right ∪ final)) ?_).trans ?_
  · intro world hit
    obtain ⟨good, selected⟩ := hit
    obtain ⟨leftEq, rightEq, finalEq⟩ := fixed world
    rcases selected with ⟨position, input, witness⟩ | ⟨position, input, witness⟩ | ⟨position, input, witness⟩
    · exact Or.inl ⟨good, position, input,
        scalarHealingAt_transport leftEq leftRoles.1.symm leftRoles.2.symm witness⟩
    · exact Or.inr (Or.inl ⟨good, position, input,
        scalarHealingAt_transport rightEq rightRoles.1.symm rightRoles.2.symm witness⟩)
    · exact Or.inr (Or.inr ⟨good, position, input,
        scalarHealingAt_transport finalEq finalRoles.1.symm finalRoles.2.symm witness⟩)
  · have union := (measure_union_le left (right ∪ final)).trans
      (add_le_add (bound leftParams leftGeometry) ((measure_union_le right final).trans
        (add_le_add (bound rightParams rightGeometry) (bound finalParams finalGeometry))))
    simpa only [show (3 : ENNReal) = 1 + (1 + 1) by norm_num, add_mul, one_mul] using union

section

local instance : DecidableEq Digest := NativeGoldColumnAuthentication.digestDecidableEq

open MeasureTheory ProbabilityTheory in
open InputIndexedOracle (law) in
/-- The accepting false-claim event on good histories is covered by the
safe mismatch event and the schedule's good scalar-healing event. -/
theorem comparisonSchedule_falseClaim_le (program : Program (Option Transcript))
    (schedule : World → ComparisonSchedule) (sizes : ∀ world, (schedule world).ScalarSizes)
    (start : World → Transcript) (profile dummy : Digest)
    (opened : ∀ world returned, (run program world).run.1 = some returned →
      (run (runVerifierStages (schedule world).stages (start world)) world).run.1 = some returned)
    (included : ∀ world, (run (runVerifierStages (schedule world).stages (start world)) world).run.2.Sublist
      (run program world).run.2) :
    law {world | (∃ returned, (run program world).run.1 = some returned) ∧
      ScalarHealingGood program world dummy ∧
      (schedule world).FalseScalarClaim (sizes world) program world (start world) profile dummy} ≤
      law {world | (∃ returned, (run program world).run.1 = some returned) ∧
        (schedule world).Mismatch program world (start world) profile dummy ∧
        CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
          (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2} +
      law {world | ScalarHealingGood program world dummy ∧
        (schedule world).ScalarHealing (sizes world) program world dummy} := by
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro world ⟨⟨returned, accepted⟩, good, falseClaim⟩
  rcases (schedule world).mismatch_or_scalarHealing (sizes world) program world (start world)
    returned profile dummy (opened world returned accepted) (included world) good falseClaim with mismatch | hit
  · exact Or.inl ⟨⟨returned, accepted⟩, mismatch, good.roots⟩
  · exact Or.inr ⟨good, hit⟩

open MeasureTheory ProbabilityTheory in
open ClosedByteMachine (Instruction State Tape take initialise) in
open InputIndexedOracle (law) in
open ClosedByteMachineBabyBearFieldWork (OpeningKeyBudget) in
/-- Bound accepted, safe comparison mismatches under the representative
registry sizes and repetition counts. Classifications use actual prefixes. -/
theorem comparisonSchedule_mismatch_le_work (code : List Instruction) (publicData : Input)
    (privateData : Tape → Input) (fuel : ℕ) (chooseSchedule : ClosedByteMachine.State → ComparisonSchedule)
    (start : ClosedByteMachine.State → Transcript) (profile dummy : Digest)
    (extraFields : ENNReal) (extraBatch extraSingle : ℕ)
    (covered : ∀ world,
      let attacker := take code publicData fuel (initialise code privateData)
      let state := (run attacker world).run.1
      let schedule := chooseSchedule state
      let valid := fun input : Transcript => NativeTranscriptFraming.Framed input ∧ input.profile = profile
      valid (start state) ∧
      (schedule.leftHalf.data.requests.val.map Request.repetitions).sum ≤ 4 ∧
      schedule.leftHalf.registry.val.length ≤ 9 ∧
      (schedule.rightHalf.data.requests.val.map Request.repetitions).sum ≤ 4 ∧
      schedule.rightHalf.registry.val.length ≤ 9 ∧
      (schedule.finalLookup.data.requests.val.map Request.repetitions).sum ≤ 7 ∧
      schedule.finalLookup.registry.val.length ≤ 15 ∧
      (schedule.otherStages.map VerifierStage.fieldBudget).sum ≤ extraFields ∧
      (schedule.otherStages.map VerifierStage.indexBudget).sum ≤ extraBatch ∧
      (schedule.otherStages.map VerifierStage.columnBudget).sum ≤ extraSingle ∧
      (∀ stage ∈ schedule.stages, ∀ input, valid input →
        OpeningKeyBudget profile (stage.runFrom input) world stage.fieldBudget ∧
        NativeBabyBearBatchIndexKey.KeyBudget (stage.runFrom input) world stage.indexBudget ∧
        NativeBabyBearSingleIndexCut.ColumnKeyBudget (stage.runFrom input) world stage.columnBudget ∧
        (∀ returned, (run (stage.runFrom input) world).run.1 = some returned →
          valid returned ∧ NativeBabyBearBatchIndexKey.FieldBeforeIndex (run (stage.runFrom input) world).run.2 ∧
          NativeBabyBearSingleIndexCut.FieldBeforeIndex profile (run (stage.runFrom input) world).run.2))) :
    let attacker := take code publicData fuel (initialise code privateData)
    let verifier := fun state => runVerifierStages (chooseSchedule state).stages (start state)
    let program := bind attacker verifier
    let work := ClosedByteMachineWork.expectedWork code publicData privateData
    law {world |
      let state := (run attacker world).run.1
      (∃ returned : Transcript, (run program world).run.1 = some returned) ∧
      (chooseSchedule state).Mismatch program world (start state) profile dummy ∧
      CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
        (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2}
      ≤ (1 / (2 : ENNReal)^133) * work +
        (extraFields + 2 * (1 / (2 : ENNReal)^141) * extraBatch +
          2 * (1 / (2 : ENNReal)^141) * extraSingle) := by
  intro attacker verifier program work
  apply runVerifierStages_comparison_mismatch_le_work code publicData privateData fuel
    (fun state => (chooseSchedule state).stages) start profile dummy extraFields extraBatch extraSingle
  · intro world
    obtain ⟨framed, leftRep, leftSlots, rightRep, rightSlots, finalRep, finalSlots, field, batch, single, stages⟩ :=
      covered world
    let schedule := chooseSchedule (run attacker world).run.1
    obtain ⟨fieldBound, batchBound, singleBound⟩ := comparisonStages_budget schedule.before schedule.between
      schedule.beforeFinal schedule.afterFinal schedule.leftHalf schedule.rightHalf schedule.finalLookup
      leftRep leftSlots rightRep rightSlots finalRep finalSlots
    change (schedule.otherStages.map VerifierStage.fieldBudget).sum ≤ extraFields at field
    change (schedule.otherStages.map VerifierStage.indexBudget).sum ≤ extraBatch at batch
    change (schedule.otherStages.map VerifierStage.columnBudget).sum ≤ extraSingle at single
    refine ⟨framed, fieldBound.trans ?_, batchBound.trans ?_, singleBound.trans ?_, stages⟩
    · simpa only [ComparisonSchedule.otherStages, add_assoc, add_left_comm, add_comm] using
      add_le_add field (le_refl ((4 * ClosedByteMachineBabyBearFieldWork.roleRate .helper +
        9 * ClosedByteMachineBabyBearFieldWork.roleRate .source) +
        (4 * ClosedByteMachineBabyBearFieldWork.roleRate .helper + 9 * ClosedByteMachineBabyBearFieldWork.roleRate .source) +
        (7 * ClosedByteMachineBabyBearFieldWork.roleRate .finalHelper +
          15 * ClosedByteMachineBabyBearFieldWork.roleRate .finalSource)))
    · simpa only [ComparisonSchedule.otherStages, Nat.add_comm extraBatch 33] using Nat.add_le_add_right batch 33
    · simpa only [ComparisonSchedule.otherStages, Nat.add_comm extraSingle 15] using Nat.add_le_add_right single 15
  · intro world hit
    obtain ⟨⟨returned, accepted⟩, mismatch, safe⟩ := hit
    let state := (run attacker world).run.1
    let schedule := chooseSchedule state
    have opened : (run (verifier state) world).run.1 = some returned := by
      change (run (bind attacker verifier) world).run.1 = some returned at accepted
      rwa [OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
    have included : (run (verifier state) world).run.2.Sublist (run program world).run.2 := by
      change (run (verifier state) world).run.2.Sublist (run (bind attacker verifier) world).run.2
      rw [OracleProgram.run_bind, ObservationReplay.run_bind]
      exact List.sublist_append_right _ _
    exact ⟨⟨returned, accepted⟩, comparisonStages_classify program world schedule.before schedule.between
      schedule.beforeFinal schedule.afterFinal schedule.leftHalf schedule.rightHalf schedule.finalLookup
      (start state) returned profile dummy safe opened included mismatch⟩

/-- Convert the native healing charge to a dyadic rate and use the
closed machine's startup work to pay for the three registered calls. -/
theorem comparisonSchedule_scalar_rate (work : ENNReal) (extra : ℕ) (startup : 4 ≤ work) :
    3 * (((4 : ENNReal) / (NativeFields.babyBearModulus ^ 6 : ℕ)) * (work + (189 + extra : ℕ))) ≤
      (1 / (2 : ENNReal)^170) * work + (1 / (2 : ENNReal)^176) * extra := by
  let rate : ENNReal := 1 / 2^176
  have exactRate : (12 : NNReal) / (NativeFields.babyBearModulus ^ 6 : ℕ) ≤ 1 / 2^176 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    norm_num [NativeFields.babyBearModulus]
  have perKey : (12 : ENNReal) / (NativeFields.babyBearModulus ^ 6 : ℕ) ≤ rate := by
    simpa only [rate, ENNReal.coe_div (by norm_num [NativeFields.babyBearModulus] :
        ((NativeFields.babyBearModulus ^ 6 : ℕ) : NNReal) ≠ 0),
      ENNReal.coe_div (by positivity : (2 : NNReal)^176 ≠ 0), ENNReal.coe_natCast,
      ENNReal.coe_pow, ENNReal.coe_ofNat, ENNReal.coe_one] using ENNReal.coe_le_coe.mpr exactRate
  have budget : (189 : ENNReal) ≤ 63 * work := calc
    _ ≤ 63 * 4 := by norm_num
    _ ≤ _ := mul_le_mul' le_rfl startup
  have factor : rate * 64 = 1 / (2 : ENNReal)^170 := by
    have exactFactor : (1 / 2^176 : NNReal) * 64 = 1 / 2^170 := by
      apply NNReal.coe_injective
      push_cast
      norm_num
    simpa only [rate, ENNReal.coe_div (by positivity : (2 : NNReal)^176 ≠ 0),
      ENNReal.coe_div (by positivity : (2 : NNReal)^170 ≠ 0), ENNReal.coe_mul,
      ENNReal.coe_pow, ENNReal.coe_ofNat, ENNReal.coe_one] using congrArg ((↑) : NNReal → ENNReal) exactFactor
  calc
    _ = ((12 : ENNReal) / (NativeFields.babyBearModulus ^ 6 : ℕ)) * (work + (189 + extra : ℕ)) := by
      rw [show (12 : ENNReal) = 3 * 4 by norm_num]
      simp only [ENNReal.div_eq_inv_mul]
      ac_rfl
    _ ≤ rate * (work + (189 + extra : ℕ)) := mul_le_mul' perKey le_rfl
    _ ≤ rate * (64 * work + extra) := by
      apply mul_le_mul' le_rfl
      rw [Nat.cast_add, Nat.cast_ofNat, ← add_assoc]
      apply add_le_add_left
      calc
        work + 189 ≤ work + 63 * work := add_le_add_right budget _
        _ = 1 * work + 63 * work := by rw [one_mul]
        _ = 64 * work := by rw [← add_mul]; norm_num
    _ = _ := by rw [mul_add, ← mul_assoc, factor]

open MeasureTheory ProbabilityTheory in
open ClosedByteMachine (Instruction State Tape take initialise) in
open InputIndexedOracle (law) in
open ClosedByteMachineBabyBearFieldWork (OpeningKeyBudget) in
/-- Combine the safe terminal-mismatch and scalar-healing charges for
the accepted false-claim event of the same native schedule. -/
theorem comparisonSchedule_falseClaim_le_work (code : List Instruction) (publicData : Input)
    (privateData : Tape → Input) (fuel : ℕ) (chooseSchedule : State → ComparisonSchedule)
    (sizes : ∀ state, (chooseSchedule state).ScalarSizes)
    (start : State → Transcript) (profile dummy : Digest)
    (extraFields : ENNReal) (extraBatch extraSingle extraScalar : ℕ)
    (leftParams rightParams finalParams : Parameters)
    (leftGeometry : ScalarHealingGeometry leftParams)
    (rightGeometry : ScalarHealingGeometry rightParams)
    (finalGeometry : ScalarHealingGeometry finalParams)
    (leftRoles : leftGeometry.source = .source ∧ leftGeometry.helper = .helper)
    (rightRoles : rightGeometry.source = .source ∧ rightGeometry.helper = .helper)
    (finalRoles : finalGeometry.source = .finalSource ∧ finalGeometry.helper = .finalHelper)
    (fixed : ∀ world,
      let state := (run (take code publicData fuel (initialise code privateData)) world).run.1
      let schedule := chooseSchedule state
      schedule.leftHalf.params = leftParams ∧ schedule.rightHalf.params = rightParams ∧
        schedule.finalLookup.params = finalParams)
    (mismatchCovered : ∀ world,
      let attacker := take code publicData fuel (initialise code privateData)
      let state := (run attacker world).run.1
      let schedule := chooseSchedule state
      let valid := fun input : Transcript => NativeTranscriptFraming.Framed input ∧ input.profile = profile
      valid (start state) ∧
      (schedule.leftHalf.data.requests.val.map Request.repetitions).sum ≤ 4 ∧
      schedule.leftHalf.registry.val.length ≤ 9 ∧
      (schedule.rightHalf.data.requests.val.map Request.repetitions).sum ≤ 4 ∧
      schedule.rightHalf.registry.val.length ≤ 9 ∧
      (schedule.finalLookup.data.requests.val.map Request.repetitions).sum ≤ 7 ∧
      schedule.finalLookup.registry.val.length ≤ 15 ∧
      (schedule.otherStages.map VerifierStage.fieldBudget).sum ≤ extraFields ∧
      (schedule.otherStages.map VerifierStage.indexBudget).sum ≤ extraBatch ∧
      (schedule.otherStages.map VerifierStage.columnBudget).sum ≤ extraSingle ∧
      (∀ stage ∈ schedule.stages, ∀ input, valid input →
        OpeningKeyBudget profile (stage.runFrom input) world stage.fieldBudget ∧
        NativeBabyBearBatchIndexKey.KeyBudget (stage.runFrom input) world stage.indexBudget ∧
        NativeBabyBearSingleIndexCut.ColumnKeyBudget (stage.runFrom input) world stage.columnBudget ∧
        (∀ returned, (run (stage.runFrom input) world).run.1 = some returned →
          valid returned ∧ NativeBabyBearBatchIndexKey.FieldBeforeIndex (run (stage.runFrom input) world).run.2 ∧
          NativeBabyBearSingleIndexCut.FieldBeforeIndex profile (run (stage.runFrom input) world).run.2)))
    (scalarCovered : ∀ world,
      let state := (run (take code publicData fuel (initialise code privateData)) world).run.1
      ScalarKeyBudget (runVerifierStages (chooseSchedule state).stages (start state)) world (189 + extraScalar)) :
    let attacker := take code publicData fuel (initialise code privateData)
    let program := bind attacker (fun state => runVerifierStages (chooseSchedule state).stages (start state))
    let work := ClosedByteMachineWork.expectedWork code publicData privateData
    law {world |
      let state := (run attacker world).run.1
      (∃ returned : Transcript, (run program world).run.1 = some returned) ∧
      ScalarHealingGood program world dummy ∧
      (chooseSchedule state).FalseScalarClaim (sizes state) program world (start state) profile dummy} ≤
      ((1 / (2 : ENNReal)^133) * work +
        (extraFields + 2 * (1 / (2 : ENNReal)^141) * extraBatch +
          2 * (1 / (2 : ENNReal)^141) * extraSingle)) +
      ((1 / (2 : ENNReal)^170) * work + (1 / (2 : ENNReal)^176) * extraScalar) := by
  intro attacker program work
  have mismatch := comparisonSchedule_mismatch_le_work code publicData privateData fuel chooseSchedule
    start profile dummy extraFields extraBatch extraSingle mismatchCovered
  have healing := comparisonSchedule_good_healing_le_work code publicData privateData fuel chooseSchedule sizes
    start dummy extraScalar leftParams rightParams finalParams leftGeometry rightGeometry finalGeometry
    leftRoles rightRoles finalRoles fixed scalarCovered
  let state (world : World) := (run attacker world).run.1
  refine (comparisonSchedule_falseClaim_le program (fun world => chooseSchedule (state world))
    (fun world => sizes (state world)) (fun world => start (state world)) profile dummy ?_ ?_).trans
    (add_le_add mismatch (healing.trans (comparisonSchedule_scalar_rate work extraScalar
      (ClosedByteMachineWork.four_le_expectedWork code publicData privateData))))
  · intro world returned accepted
    rw [show program = bind attacker (fun state => runVerifierStages (chooseSchedule state).stages (start state))
      from rfl, OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
    exact accepted
  · intro world
    rw [show program = bind attacker (fun state => runVerifierStages (chooseSchedule state).stages (start state))
      from rfl, OracleProgram.run_bind, ObservationReplay.run_bind]
    exact List.sublist_append_right _ _


open MeasureTheory ProbabilityTheory in
open InputIndexedOracle (law) in
/-- Expected charge for early seed quotes over the complete native run. -/
def scalarSeedOrderCharge {A : Type} (program : Program A) : ENNReal :=
  ∑' position : ℕ, ∫⁻ world,
    let past := (OracleProgram.runPrefix position program world).run
    CausalSeedExposure.risk OracleProgramMachine.step past + PendingSeedQuote.risk OracleProgramMachine.step past ∂law

open MeasureTheory ProbabilityTheory in
open InputIndexedOracle (law) in
theorem scalar_seedOrder_le_charge {A : Type} (program : Program A) :
    law {world | SeedQuoteOrder.Bad OracleProgramMachine.step program world} ≤ scalarSeedOrderCharge program := by
  let positionEvent (position : ℕ) := {world |
    let past := (OracleProgram.runPrefix position program world).run
    CausalSeedExposure.event OracleProgramMachine.step past world ∨ PendingSeedQuote.event OracleProgramMachine.step past world}
  have eventEq : {world | SeedQuoteOrder.Bad OracleProgramMachine.step program world} =
      ⋃ position : ℕ, positionEvent position := by
    ext world
    simp only [SeedQuoteOrder.Bad, OracleProgramMachine.take_run, Set.mem_ofPred_eq, Set.mem_iUnion, positionEvent]
  rw [eventEq]
  refine (measure_iUnion_le _).trans (tsum_le_tsum fun position => ?_)
  let replay := OracleProgram.prefix_replay position program
  change law ({world | CausalSeedExposure.event OracleProgramMachine.step
      (OracleProgram.runPrefix position program world).run world} ∪
    {world | PendingSeedQuote.event OracleProgramMachine.step
      (OracleProgram.runPrefix position program world).run world}) ≤ _
  refine (measure_union_le _ _).trans ?_
  have separate := congrArg₂ (fun (x y : ENNReal) => x + y)
    (CausalSeedExposure.averaged_event OracleProgramMachine.step replay)
    (PendingSeedQuote.averaged_event OracleProgramMachine.step replay)
  exact le_of_eq (separate.trans (lintegral_add_left
    (OracleExecutionLaw.score_measurable replay (CausalSeedExposure.risk OracleProgramMachine.step)) _).symm)

open OracleSpec OracleComp in
/-- The shared checkpoint monitor is instantiated with the native BabyBear row encoding. -/
def scalarRootCharge {A : Type} (program : Program A) (dummy : Digest) : ENNReal :=
  let shape := NativeMerkleShapeFamily.shape
  let encoding := NativeBabyBearColumnAuthentication.encoding
  ExpectedHazard.charge
    (CheckpointExecution.handler (QueryImpl.ofLift unifSpec ProbComp) encoding dummy shape)
    (CheckpointCollision.loss unifSpec shape)
    ((NativeRootFamilyFreeze.compile NativeParentLedger.empty program).run NativeShakeCache.empty)
    (CheckpointExecution.empty shape)

open MeasureTheory ProbabilityTheory OracleSpec OracleComp in
open InputIndexedOracle (law) in
theorem scalar_unsafeRoots_le_charge {A : Type} (program : Program A) (dummy : Digest) :
    law {world | ¬CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2} ≤
      scalarRootCharge program dummy := by
  let shape := NativeMerkleShapeFamily.shape
  let enc := NativeBabyBearColumnAuthentication.encoding
  have transfer := NativeRootFamilyState.from_empty program enc dummy
    (fun result => ¬CheckpointCollision.Safe enc dummy shape result.2)
  change law {world | ¬CheckpointCollision.Safe enc dummy shape
    (NativeRootFamilyHistory.reconstruct enc dummy (run program world).run.2).2} = _ at transfer
  rw [transfer]
  unfold NativeRootFamilyFreeze.execute
  have decisions : (fun left right : Digest => Fintype.decidablePiFintype left right) =
      NativeGoldColumnAuthentication.digestDecidableEq := Subsingleton.elim _ _
  rw [decisions]
  exact ExpectedHazard.terminal_failure_le_charge _ _ _
    (CheckpointCollision.step_loss_bound (QueryImpl.ofLift unifSpec ProbComp) enc dummy shape)
    ((NativeRootFamilyFreeze.compile NativeParentLedger.empty program).run NativeShakeCache.empty)
    (CheckpointExecution.empty shape) (CheckpointCollision.safe_empty enc dummy shape)

open MeasureTheory ProbabilityTheory in
open InputIndexedOracle (law) in
/-- Charge each history exclusion once for the entire ambient program. -/
def scalarHistoryCharge {A : Type} (program : Program A) (dummy : Digest) : ENNReal :=
  (∫⁻ world, ProgramReceiptCoverage.totalCharge program world ∂law) +
    ((∫⁻ world, ProgramReceiptCollision.totalCharge program world ∂law) +
      (scalarSeedOrderCharge program +
        ((∫⁻ world, ProgramParentSeedCollision.totalCharge program world ∂law) + scalarRootCharge program dummy)))

open MeasureTheory ProbabilityTheory in
open InputIndexedOracle (law) in
theorem scalar_not_good_le_charge {A : Type} (program : Program A) (dummy : Digest) :
    law {world | ¬ScalarHealingGood program world dummy} ≤ scalarHistoryCharge program dummy := by
  classical
  let receiptCoverage := {world | ProgramReceiptCoverage.Bad program world}
  let receiptCollision := {world | ProgramReceiptCollision.Bad program world}
  let seedOrder := {world | SeedQuoteOrder.Bad OracleProgramMachine.step program world}
  let seedCollision := {world | ProgramParentSeedCollision.Bad program world}
  let unsafeRoots := {world | ¬CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy
    NativeMerkleShapeFamily.shape
    (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2}
  refine (measure_mono (t := receiptCoverage ∪ (receiptCollision ∪ (seedOrder ∪ (seedCollision ∪ unsafeRoots)))) ?_).trans ?_
  · intro world notGood
    by_contra outside
    simp only [Set.mem_union, not_or] at outside
    exact notGood ⟨outside.1, outside.2.1, outside.2.2.1, outside.2.2.2.1, not_not.mp outside.2.2.2.2⟩
  · exact (measure_union_le _ _).trans (add_le_add (ProgramReceiptCoverage.bad_le program)
      ((measure_union_le _ _).trans (add_le_add (ProgramReceiptCollision.bad_le program)
        ((measure_union_le _ _).trans (add_le_add (scalar_seedOrder_le_charge program)
          ((measure_union_le _ _).trans (add_le_add (ProgramParentSeedCollision.bad_le program)
            (scalar_unsafeRoots_le_charge program dummy))))))))

open MeasureTheory ProbabilityTheory in
open InputIndexedOracle (law) in
/-- Remove the good-history guard from any probability estimate by
adding the ambient program's expected history charge. -/
theorem scalar_event_le_good_add_charge {A : Type} (program : Program A) (dummy : Digest)
    (event : Set World) (bound : ENNReal)
    (safe : law {world | world ∈ event ∧ ScalarHealingGood program world dummy} ≤ bound) :
    law event ≤ bound + scalarHistoryCharge program dummy := by
  refine (measure_mono (t := {world | world ∈ event ∧ ScalarHealingGood program world dummy} ∪
    {world | ¬ScalarHealingGood program world dummy}) ?_).trans
      ((measure_union_le _ _).trans (add_le_add safe (scalar_not_good_le_charge program dummy)))
  intro world hit
  by_cases good : ScalarHealingGood program world dummy
  · exact Or.inl ⟨hit, good⟩
  · exact Or.inr good


open OracleProgram (run) in
open InputIndexedOracle (law) in
open ClosedByteMachineRootBudget (inputWork) in
open MeasureTheory ProbabilityTheory in
set_option maxHeartbeats 700000 in
/-- The complete history exceptions can be charged to any measurable work
accounting that bounds the actual execution's observation and input sizes. -/
theorem scalar_not_good_le_history_work {A : Type}
    (program : Program A) (dummy : NativeRootMessage.Digest)
    (lifetime : World → ENNReal) (measured : Measurable lifetime)
    (threshold verifierEntries verifierBytes : ℕ) (positive : 0 < threshold)
    (chargedLog : ∀ world,
      ((run program world).run.2.length : ENNReal) ≤ lifetime world + verifierEntries ∧
      (inputWork (run program world).run.2 : ENNReal) ≤ lifetime world + verifierBytes) :
    let work := ∫⁻ world, lifetime world ∂law
    let cutoff := threshold + max verifierEntries verifierBytes
    law {world | ¬ScalarHealingGood program world dummy} ≤
      work / (threshold : ENNReal) +
      (work + verifierEntries) *
        (ReferenceRiskBudget.rate cutoff + (SeedOrderRiskBudget.rate cutoff + NativeRootFamilyMaskedRisk.cutoffRate cutoff)) := by
  intro work cutoff
  let tail := {world | (threshold : ENNReal) ≤ lifetime world}
  let reference := {world | ReferenceLowProbability.Low program cutoff world}
  let seed := {world | SeedOrderRiskBudget.Low program cutoff world}
  let enc := NativeBabyBearColumnAuthentication.encoding
  let roots := {world | NativeRootFamilyMaskedRisk.MaskedFailure enc program dummy cutoff world}
  have small (world : World) (below : lifetime world < (threshold : ENNReal)) (position : ℕ) :
      ReferenceMaskedEvents.small cutoff (OracleProgram.runPrefix position program world).run := by
    have prefixLog := OracleProgramMachine.log_prefix_run position program world
    rw [OracleProgramMachine.take_run] at prefixLog
    obtain ⟨entries, bytes⟩ := chargedLog world
    have entryCap := Nat.le_max_left verifierEntries verifierBytes
    have byteCap := Nat.le_max_right verifierEntries verifierBytes
    have ltCutoff (size cap : ℕ) (bound : (size : ENNReal) ≤ lifetime world + cap)
        (capLe : cap ≤ max verifierEntries verifierBytes) : size < cutoff := by
      have paid : (size : ENNReal) ≤ lifetime world + ((max verifierEntries verifierBytes : ℕ) : ENNReal) :=
        bound.trans (add_le_add_right (Nat.cast_le.mpr capLe) _)
      have belowCutoff : (size : ENNReal) < (cutoff : ENNReal) := by
        rw [show cutoff = threshold + max verifierEntries verifierBytes from rfl, Nat.cast_add]
        exact paid.trans_lt (ENNReal.add_lt_add_right (by finiteness) below)
      exact Nat.cast_lt.mp belowCutoff
    exact ⟨ltCutoff _ _ ((Nat.cast_le.mpr prefixLog.length_le).trans entries) entryCap,
      ltCutoff _ _ ((Nat.cast_le.mpr (ReferenceLowProbability.inputWork_mono prefixLog)).trans bytes) byteCap⟩
  have included : {world | ¬ScalarHealingGood program world dummy} ⊆
      tail ∪ (reference ∪ (seed ∪ roots)) := by
    intro world notGood
    by_cases high : (threshold : ENNReal) ≤ lifetime world
    · exact Or.inl high
    have below := lt_of_not_ge high
    by_cases other : GlobalReferenceBad.OtherBad program world
    · obtain ⟨position, hit⟩ := (ReferenceLowProbability.other_iff program world).mp other
      exact Or.inr (Or.inl ⟨position, small world below position, hit⟩)
    by_cases order : SeedQuoteOrder.Bad OracleProgramMachine.step program world
    · obtain ⟨position, hit⟩ := (SeedOrderRiskBudget.bad_iff program world).mp order
      exact Or.inr (Or.inr (Or.inl ⟨position, (small world below position).1, hit⟩))
    refine Or.inr (Or.inr (Or.inr ?_))
    apply NativeRootFamilyMaskedRisk.maskedFailure_of_small enc program dummy cutoff world (small world below)
    intro safe
    have decisions : (fun left right : NativeRootMessage.Digest => Fintype.decidablePiFintype left right) =
        NativeGoldColumnAuthentication.digestDecidableEq := Subsingleton.elim _ _
    rw [decisions] at safe
    apply notGood
    exact ⟨fun bad => other (Or.inr (Or.inr (Or.inl bad))),
      fun bad => other (Or.inr (Or.inr (Or.inr bad))), order, fun bad => other (Or.inl bad), safe⟩

  have high : law tail ≤ work / (threshold : ENNReal) :=
    meas_ge_le_lintegral_div (μ := law) measured.aemeasurable
      (Nat.cast_ne_zero.mpr (Nat.ne_of_gt positive)) (ENNReal.natCast_ne_top threshold)
  have charge (score : World → ENNReal) (rate : ENNReal)
      (scores : ∀ world, score world ≤ (run program world).run.2.length * rate) :
      (∫⁻ world, score world ∂law) ≤ (work + verifierEntries) * rate := by
    refine (lintegral_mono (fun world => (scores world).trans
      (mul_le_mul' (chargedLog world).1 le_rfl))).trans ?_
    have integrand : Measurable (fun world => lifetime world + (verifierEntries : ENNReal)) :=
      measured.add measurable_const
    rw [lintegral_mul_const rate integrand,
      lintegral_add_left measured (fun _ => (verifierEntries : ENNReal)), lintegral_const]
    simp [work]
  have lowRef : law reference ≤ (work + verifierEntries) * ReferenceRiskBudget.rate cutoff :=
    (ReferenceLowProbability.bound program cutoff).trans
      (charge _ _ (ReferenceRiskBudget.total_le_log program cutoff))
  have lowSeed : law seed ≤ (work + verifierEntries) * SeedOrderRiskBudget.rate cutoff :=
    (SeedOrderRiskBudget.low_bound program cutoff).trans
      (charge _ _ (SeedOrderRiskBudget.total_le_log program cutoff))
  have lowRoot : law roots ≤ (work + verifierEntries) * NativeRootFamilyMaskedRisk.cutoffRate cutoff :=
    (NativeRootFamilyMaskedRisk.maskedFailure_le_charge enc program dummy cutoff).trans
      (charge _ _ (fun world => NativeRootFamilyMaskedRisk.maskedCharge_le_log enc program dummy cutoff world))
  have low := (measure_union_le reference (seed ∪ roots)).trans
    (add_le_add lowRef ((measure_union_le seed roots).trans (add_le_add lowSeed lowRoot)))
  rw [← mul_add, ← mul_add] at low
  exact (measure_mono included).trans ((measure_union_le tail _).trans (add_le_add high low))


open MeasureTheory ProbabilityTheory in
open InputIndexedOracle (law) in
open ClosedByteMachine (Instruction State Tape take initialise) in
open ClosedByteMachineRootBudget (inputWork) in
/-- Bound the receipt, seed and root history exceptions by one shared work tail
and the masked charges for the complete attacker and verifier log. -/
theorem scalar_not_good_le_work {A : Type} (code : List Instruction) (publicData : Input)
    (privateData : Tape → Input) (fuel threshold verifierEntries verifierBytes : ℕ)
    (verify : State → Program A) (dummy : Digest) (positive : 0 < threshold)
    (covered : ∀ world,
      let state := (run (take code publicData fuel (initialise code privateData)) world).run.1
      let log := (run (verify state) world).run.2
      log.length ≤ verifierEntries ∧ inputWork log ≤ verifierBytes) :
    let program := bind (take code publicData fuel (initialise code privateData)) verify
    let work := ClosedByteMachineWork.expectedWork code publicData privateData
    let cutoff := threshold + max verifierEntries verifierBytes
    law {world | ¬ScalarHealingGood program world dummy} ≤
      work / (threshold : ENNReal) +
      (work + verifierEntries) *
        (ReferenceRiskBudget.rate cutoff + (SeedOrderRiskBudget.rate cutoff + NativeRootFamilyMaskedRisk.cutoffRate cutoff)) := by
  intro program work cutoff
  let attacker := take code publicData fuel (initialise code privateData)
  let lifetime := ClosedByteMachineWork.lifetimeWork code publicData privateData
  have chargedLog (world : World) :
      ((run program world).run.2.length : ENNReal) ≤ lifetime world + verifierEntries ∧
      (inputWork (run program world).run.2 : ENNReal) ≤ lifetime world + verifierBytes := by
    have lifetimeLe : ClosedByteMachineWork.prefixWork code publicData privateData fuel world ≤ lifetime world :=
      le_iSup (fun i => ClosedByteMachineWork.prefixWork code publicData privateData i world) fuel
    obtain ⟨entries, bytes⟩ := covered world
    change ((run (bind attacker verify) world).run.2.length : ENNReal) ≤ lifetime world + verifierEntries ∧ _
    rw [show program = bind attacker verify from rfl, OracleProgram.run_bind, ObservationReplay.run_bind,
      List.length_append, ClosedByteMachineRootBudget.inputWork_append]
    push_cast
    constructor
    · exact add_le_add ((Nat.cast_le.mpr
        (ClosedByteMachineLogWork.log_le_work code publicData fuel (initialise code privateData) world)).trans lifetimeLe)
        (Nat.cast_le.mpr entries)
    · exact add_le_add ((Nat.cast_le.mpr
        (ClosedByteMachineRootBudget.take_inputWork_le code publicData fuel (initialise code privateData) world)).trans lifetimeLe)
        (Nat.cast_le.mpr bytes)
  exact scalar_not_good_le_history_work program dummy lifetime
    (ClosedByteMachineWork.lifetimeWork_measurable code publicData privateData)
    threshold verifierEntries verifierBytes positive chargedLog

end


end

end FormalProof4FHE.HasteBoots.NativeBabyBearLookupRegistry
