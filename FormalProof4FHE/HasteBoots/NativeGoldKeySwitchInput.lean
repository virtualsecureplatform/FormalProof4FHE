module
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchSampling
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchTables
public import FormalProof4FHE.HasteBoots.NativeGoldPackedFoldQuery
public import FormalProof4FHE.HasteBoots.MatrixCompression

@[expose] public section

/-! Authenticate the duplicated negative accumulator mask at the actual
nine-phase public input query. Expected words are computed from the public
table. The single PCS call receives the completed sampler's parent. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInput
open NativeGoldKeySwitchWire (Input)
open NativeGoldNttRelationSampling (Compression)
open NativeGoldPackedFold (Table)
open NativeLookupRequestWire (Row)
open NativeGoldPcsWire (Query)
open NativeTranscript (Transcript)
open NativeRootMessage (Digest)
open InputIndexedOracle (World)
open OracleProgram (Program bind run)
noncomputable section

structure Context where
  input : Input
  tables : NativeGoldBlockCode.Tables
  parent : Transcript
  table : Table
  fieldFuel : ℕ
  workerFuel : ℕ
structure Bound where
  context : Digest
  words : Row
  parent : Transcript
def binding (ctx : Context) : Program (Option Bound) :=
  bind (NativeBrakedownContext.context NativeGoldBlockCode.description.row (ctx.input.parameters 3)) (fun context => match context with
    | none => .pure none
    | some context => .pure ((NativeGoldNttRelationData.vector ctx.table.values).map (fun words =>
        ⟨context,words,NativeTranscript.appendBytes ctx.parent (NativeTranscript.utf8 "canonical key-switch known input v1")
          (List.ofFn context ++ (List.ofFn ctx.input.proof.input ++ NativeLookupRequestWire.rowCodec.encode words))⟩)))
def sampling (ctx : Context) (bound : Bound) :=
  NativeGoldKeySwitchSampling.compress (ctx.input.parameters 3).width ctx.fieldFuel (ctx.input.parameters 3).numVariables.val ⟨bound.parent,[]⟩
structure Work where
  bound : Bound
  sampled : Compression
  query : Query
  value : Row
def prepare (ctx : Context) (bound : Bound) (sampled : Compression) : Option Work :=
  (NativeGoldPcsWire.fromPairs sampled.pairs).bind (fun query =>
    (NativeGoldPackedFold.evaluate ctx.table sampled.pairs).bind (fun words =>
      (NativeGoldNttRelationData.vector words).map (fun value => ⟨bound,sampled,query,value⟩)))
def items (ctx : Context) (work : Work) : List NativeGoldRelationOpenings.Item :=
  [((⟨ctx.input.parameters 3,ctx.input.proof.input⟩,work.value),ctx.input.proof.inputOpening)]
def openings {Memory : Type} (ctx : Context) (work : Work) (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) :=
  NativeGoldRelationOpenings.loop ctx.tables work.query ctx.fieldFuel single ctx.workerFuel 0 (items ctx work) ⟨work.sampled.parent,memory,[]⟩
inductive Outcome (Memory : Type) where
  | bindingRejected
  | sampling (bound : Bound) (result : NativeGoldNttRelationSampling.Result)
  | evaluationUnavailable (bound : Bound) (sampled : Compression)
  | verification (work : Work) (result : NativeGoldRelationOpenings.Result Memory)
def afterSampling {Memory : Type} (ctx : Context) (bound : Bound) (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) :
    NativeGoldNttRelationSampling.Result → Program (Outcome Memory)
  | .done sampled => match prepare ctx bound sampled with
      | none => .pure (.evaluationUnavailable bound sampled)
      | some work => bind (openings ctx work single memory) (fun result => .pure (.verification work result))
  | result => .pure (.sampling bound result)
def program {Memory : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) : Program (Outcome Memory) :=
  bind (binding ctx) (fun bound => match bound with
    | none => .pure .bindingRejected
    | some bound => bind (sampling ctx bound) (afterSampling ctx bound single memory))

theorem prepare_spec (ctx : Context) (bound : Bound) (sampled : Compression) (work : Work) (computed : prepare ctx bound sampled = some work) :
    work.bound = bound ∧ work.sampled = sampled ∧ work.query.models = sampled.pairs ∧
      NativeGoldPackedFold.evaluate ctx.table sampled.pairs = some work.value.val := by
  obtain ⟨query,queryAt,rest⟩ := Option.bind_eq_some_iff.mp computed
  obtain ⟨words,wordsAt,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨value,valueAt,same⟩ := Option.map_eq_some_iff.mp rest
  cases same
  exact ⟨rfl,rfl,NativeGoldPcsWire.fromPairs_spec _ _ queryAt,by rw [NativeGoldNttRelationData.vector_spec _ _ valueAt]; exact wordsAt⟩
theorem after_origin {Memory : Type} (ctx : Context) (bound : Bound) (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory)
    (previous : NativeGoldNttRelationSampling.Result) (world : World) (work : Work) (result : NativeGoldRelationOpenings.Result Memory)
    (computed : (run (afterSampling ctx bound single memory previous) world).run.1 = .verification work result) :
    previous = .done work.sampled ∧ work.bound = bound ∧ prepare ctx bound work.sampled = some work ∧
      (run (openings ctx work single memory) world).run.1 = result := by
  cases previous with
  | suspended _ _ _ _ => cases computed
  | invalid _ _ => cases computed
  | done sampled =>
      unfold afterSampling at computed
      cases prepared : prepare ctx bound sampled with
      | none => simp only [prepared,run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
      | some actual =>
          simp only [prepared,OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure] at computed
          cases computed
          have facts := prepare_spec ctx bound sampled work prepared
          exact ⟨congrArg NativeGoldNttRelationSampling.Result.done facts.2.1.symm,facts.1,by simpa only [facts.2.1] using prepared,rfl⟩
theorem program_origin {Memory : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory)
    (world : World) (work : Work) (result : NativeGoldRelationOpenings.Result Memory)
    (computed : (run (program ctx single memory) world).run.1 = .verification work result) :
    (run (binding ctx) world).run.1 = some work.bound ∧
      (run (sampling ctx work.bound) world).run.1 = .done work.sampled ∧ prepare ctx work.bound work.sampled = some work ∧
      (run (openings ctx work single memory) world).run.1 = result := by
  simp only [program,OracleProgram.run_bind,ObservationReplay.run_bind] at computed
  cases boundAt : (run (binding ctx) world).run.1 with
  | none => simp only [boundAt,run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
  | some bound =>
      simp only [boundAt,OracleProgram.run_bind,ObservationReplay.run_bind] at computed
      have facts := after_origin ctx bound single memory _ world work result computed
      exact ⟨congrArg some facts.2.1.symm,by simpa only [facts.2.1] using facts.1,
        by simpa only [facts.2.1] using facts.2.2⟩
theorem initialized {Memory : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory)
    (world : World) (work : Work) (progress : NativeGoldRelationOpenings.Progress Memory)
    (computed : (run (program ctx single memory) world).run.1 = .verification work (.done progress)) :
    progress.receipts.length = 1 ∧ work.sampled.entries.length = (ctx.input.parameters 3).numVariables.val ∧
      work.query.models = work.sampled.pairs ∧ NativeGoldPackedFold.evaluate ctx.table work.sampled.pairs = some work.value.val ∧
      ∀ receipt ∈ progress.receipts, NativeGoldRelationOpenings.Checked ctx.tables ctx.fieldFuel single ctx.workerFuel world receipt := by
  have origin := program_origin ctx single memory world work (.done progress) computed
  have sampled := (NativeGoldKeySwitchSampling.compress_trace _ _ _ ⟨work.bound.parent,[]⟩ world).completed _ origin.2.1
  have trace := NativeGoldRelationOpenings.loop_trace ctx.tables work.query ctx.fieldFuel single ctx.workerFuel 0 (items ctx work) ⟨work.sampled.parent,memory,[]⟩ world
  have ordered := congrArg List.length (trace.done_calls progress origin.2.2.2)
  have prepared := prepare_spec _ _ _ _ origin.2.2.1
  refine ⟨by simpa only [items,List.length_map,List.length_append,List.length_cons,List.length_nil,List.length_zipIdx] using ordered,
    by simpa only [List.length_nil,Nat.zero_add] using sampled.1,prepared.2.2.1,prepared.2.2.2,?_⟩
  intro receipt member
  rcases trace.receipts progress origin.2.2.2 receipt member with impossible | checked
  · cases impossible
  · exact checked.1

/-- The original known-input opening carries the value evaluated directly
from the native public input table at its sampled matrix query. -/
theorem known_input_receipt {Memory : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (work : Work) (progress : NativeGoldRelationOpenings.Progress Memory)
    (computed : (run (program ctx single memory) world).run.1 = .verification work (.done progress)) :
    ∃ receipt : NativeGoldRelationOpenings.Receipt Memory,
      receipt ∈ progress.receipts ∧ receipt.call.index = 0 ∧
      receipt.call.source = ⟨ctx.input.parameters 3, ctx.input.proof.input⟩ ∧
      receipt.call.query = work.query ∧
      NativeGoldPackedFold.evaluate ctx.table work.sampled.pairs = some receipt.call.value.val ∧
      NativeGoldRelationOpenings.Checked ctx.tables ctx.fieldFuel single ctx.workerFuel world receipt := by
  have origin := program_origin ctx single memory world work (.done progress) computed
  have facts := initialized ctx single memory world work progress computed
  have trace := NativeGoldRelationOpenings.loop_trace ctx.tables work.query ctx.fieldFuel single ctx.workerFuel 0
    (items ctx work) ⟨work.sampled.parent, memory, []⟩ world
  have ordered := trace.done_calls progress origin.2.2.2
  let call : NativeGoldRelationOpenings.Call :=
    ⟨0, ⟨ctx.input.parameters 3, ctx.input.proof.input⟩, work.query, work.value, ctx.input.proof.inputOpening⟩
  have present : call ∈ progress.receipts.map NativeGoldRelationOpenings.Receipt.call := by
    rw [ordered]
    exact List.mem_cons_self
  obtain ⟨receipt, member, same⟩ := List.mem_map.mp present
  have value := congrArg NativeGoldRelationOpenings.Call.value same
  refine ⟨receipt, member, congrArg NativeGoldRelationOpenings.Call.index same,
    congrArg NativeGoldRelationOpenings.Call.source same, congrArg NativeGoldRelationOpenings.Call.query same, ?_,
    facts.2.2.2.2 receipt member⟩
  rw [value]
  exact facts.2.2.2.1

/-- The accepted known-input claim is a typed matrix fold of the exact
packed reference ciphertext built from the original accumulator. -/
theorem known_input_packed_claim {Memory : Type} (ctx : Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (work : Work) (progress : NativeGoldRelationOpenings.Progress Memory)
    (computed : (run (program ctx single memory) world).run.1 = .verification work (.done progress))
    (constructed : NativeGoldKeySwitchTables.input ctx.input = some ctx.table)
    (columns lanes : ℕ) (degree : ctx.input.key.config.n.val = 2^(columns + lanes))
    (width : (ctx.input.parameters 3).width.val = 2^lanes) :
    let half := (ctx.input.accumulator.val.take ctx.input.key.config.n.val).map NativeGoldArithmetic.neg
    ∃ (receipt : NativeGoldRelationOpenings.Receipt Memory)
      (query : PackedSumcheckSubclaim.Query NativeFields.Goldilocks (2^lanes) (columns+1))
      (size : (half ++ half).length = 2*(2^(columns+lanes))),
      receipt ∈ progress.receipts ∧ receipt.call.index = 0 ∧
      receipt.call.source = ⟨ctx.input.parameters 3, ctx.input.proof.input⟩ ∧
      receipt.call.query = work.query ∧
      query.toList = work.sampled.pairs.map (NativeGoldPackedMeaning.pairValue (2^lanes)) ∧
      receipt.call.value.val.map NativeFieldRepresentation.goldValue =
        List.ofFn (query.fold (KeySwitchExtraction.pack
          (NativeGoldKeySwitchMeaning.cipher (2^(columns+lanes)) (half ++ half) size))) ∧
      NativeGoldRelationOpenings.Checked ctx.tables ctx.fieldFuel single ctx.workerFuel world receipt := by
  dsimp only
  obtain ⟨receipt, member, index, source, originalQuery, evaluation, checked⟩ :=
    known_input_receipt ctx single memory world work progress computed
  obtain ⟨accumulatorSize, originalWords, _, originalWidth, valid⟩ :=
    NativeGoldKeySwitchTables.input_spec ctx.input ctx.table constructed
  let half := (ctx.input.accumulator.val.take ctx.input.key.config.n.val).map NativeGoldArithmetic.neg
  have size : (half ++ half).length = 2*(2^(columns+lanes)) := by
    have count : ctx.input.key.config.n.val ≤ ctx.input.accumulator.val.length := by omega
    simp only [half, List.length_append, List.length_map, List.length_take, Nat.min_eq_left count]
    omega
  have length := ((NativeGoldPackedFold.validate_iff ctx.table).mp valid).2.2.2
  rw [originalWords, originalWidth, width] at length
  have exponents : (2 : ℕ)^ctx.table.numVars * 2^lanes = 2^(columns+1) * 2^lanes := by
    calc
      _ = (half ++ half).length := length.symm
      _ = _ := by simp only [size, Nat.pow_add, pow_one]; ring
  have variableCount := Nat.pow_right_injective (by decide : 2 ≤ 2)
    (Nat.eq_of_mul_eq_mul_right (by positivity : 0 < (2 : ℕ)^lanes) exponents)
  have table : ctx.table = ⟨columns+1, 2^lanes, half ++ half⟩ := by
    have rebuild (table : NativeGoldPackedFold.Table) : table = ⟨table.numVars, table.width, table.values⟩ := by
      cases table
      rfl
    calc
      ctx.table = ⟨ctx.table.numVars, ctx.table.width, ctx.table.values⟩ := rebuild _
      _ = _ := by rw [variableCount, originalWidth, originalWords, width]
  rw [table] at evaluation
  obtain ⟨query, sampled, claim⟩ := NativeGoldPackedFoldQuery.packed columns lanes
    (half ++ half) receipt.call.value.val size work.sampled.pairs evaluation
  exact ⟨receipt, query, size, member, index, source, originalQuery, sampled, claim, checked⟩

/-- Every matrix in the accepted known-input query has its actual completed
request and first positive read in an enclosing execution. -/
theorem compression_first_read {A Memory : Type} (program : Program A) (ctx : Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (work : Work) (progress : NativeGoldRelationOpenings.Progress Memory)
    (computed : (run (NativeGoldKeySwitchInput.program ctx single memory) world).run.1 = .verification work (.done progress))
    (observed : (run (NativeGoldKeySwitchInput.program ctx single memory) world).run.2.Sublist (run program world).run.2)
    (positive : (ctx.input.parameters 3).width.val ≠ 0)
    (entry : NativeGoldNttRelationSampling.Draw × NativeGoldCoefficientsQuery.Pair)
    (member : entry ∈ work.sampled.entries) :
    entry.1.request.label = NativeTranscript.utf8 "canonical key-switch public input challenges" ∧
    entry.1.request.count = (ctx.input.parameters 3).width ∧
    NativeGoldNttRelationSampling.Checked ctx.fieldFuel world entry ∧
    let phase := NativePrimeRequest.phase NativeFields.goldilocksModulus entry.1.request.before .vector
      entry.1.request.label entry.1.request.count
    Nonempty (ProgramFirstStreamRead.First program world phase.pending.input) := by
  have origin := program_origin ctx single memory world work (.done progress) computed
  have trace := NativeGoldKeySwitchSampling.compress_trace (ctx.input.parameters 3).width ctx.fieldFuel
    (ctx.input.parameters 3).numVariables.val ⟨work.bound.parent, []⟩ world
  have requests := (trace.requests work.sampled origin.2.1 entry member).resolve_left List.not_mem_nil
  have checked := ((trace.completed work.sampled origin.2.1).2 entry member).resolve_left List.not_mem_nil
  have sampled := (trace.completed_observed work.sampled origin.2.1 entry member).resolve_left List.not_mem_nil
  have logs : (run (sampling ctx work.bound) world).run.2.Sublist
      (run (NativeGoldKeySwitchInput.program ctx single memory) world).run.2 := by
    simp only [NativeGoldKeySwitchInput.program, OracleProgram.run_bind, ObservationReplay.run_bind, origin.1,
      origin.2.1, afterSampling, origin.2.2.1, run, CanonicalTranscriptSampler.run_pure, List.append_nil]
    exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
  refine ⟨requests.1, requests.2, checked, ?_⟩
  exact NativeGoldKeySwitchSampling.completed_first_read program world ctx.fieldFuel entry checked
    (sampled.trans (logs.trans observed)) (by rw [requests.2]; exact positive)

/-- Agreement of two distinct tables at the accepted known-input query
requires a native compression round that erases their nonzero difference. -/
theorem compression_agreement_first_read {A Memory : Type} (program : Program A) (ctx : Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (work : Work) (progress : NativeGoldRelationOpenings.Progress Memory)
    (computed : (run (NativeGoldKeySwitchInput.program ctx single memory) world).run.1 = .verification work (.done progress))
    (observed : (run (NativeGoldKeySwitchInput.program ctx single memory) world).run.2.Sublist (run program world).run.2)
    (positive : (ctx.input.parameters 3).width.val ≠ 0)
    {n : ℕ} (query : PackedSumcheckSubclaim.Query NativeFields.Goldilocks (ctx.input.parameters 3).width.val n)
    (sampled : query.toList = work.sampled.pairs.map (NativeGoldPackedMeaning.pairValue (ctx.input.parameters 3).width.val))
    (reference candidate : MatrixFold.Cube n → Fin (ctx.input.parameters 3).width.val → NativeFields.Goldilocks)
    (different : candidate ≠ reference) (agrees : query.fold candidate = query.fold reference) :
    ∃ (round : Fin n) (entry : NativeGoldNttRelationSampling.Draw × NativeGoldCoefficientsQuery.Pair),
      query.erasesAt (fun cell => candidate cell - reference cell) round ∧
      work.sampled.entries[round.val]? = some entry ∧
      query.toList[round.val]? = some (NativeGoldPackedMeaning.pairValue (ctx.input.parameters 3).width.val entry.2) ∧
      NativeGoldNttRelationSampling.Checked ctx.fieldFuel world entry ∧
      ∃ (prior : NativeGoldNttRelationSampling.Compression)
        (remaining : ℕ) (incoming : MatrixFold.Cube (remaining+1) → Fin (ctx.input.parameters 3).width.val → NativeFields.Goldilocks),
        prior.entries = work.sampled.entries.take round.val ∧
        entry.1.request = NativeGoldKeySwitchSampling.request (ctx.input.parameters 3).width prior.parent ∧
        NativeTranscriptExtension.Extends work.bound.parent prior.parent ∧
        ((prior.pairs.map (NativeGoldPackedMeaning.pairValue (ctx.input.parameters 3).width.val)).foldl
          PackedSumcheckSubclaim.Query.partialFoldStep ⟨n, fun cell => candidate cell - reference cell⟩) =
          ⟨remaining+1, incoming⟩ ∧
        incoming ≠ 0 ∧ MatrixFold.foldFirst (NativeGoldPackedMeaning.pairValue (ctx.input.parameters 3).width.val entry.2) incoming = 0 ∧
        let phase := NativePrimeRequest.phase NativeFields.goldilocksModulus entry.1.request.before .vector
          entry.1.request.label entry.1.request.count
        Nonempty (ProgramFirstStreamRead.First program world phase.pending.input) := by
  have nonzero : (fun cell => candidate cell - reference cell) ≠ 0 := by
    intro equal
    apply different
    funext cell
    exact sub_eq_zero.mp (congrFun equal cell)
  have erased : query.fold (fun cell => candidate cell - reference cell) = 0 := by
    rw [MatrixCompression.fold_sub, agrees, sub_self]
  obtain ⟨round, erasure⟩ := query.exists_erasing_round _ nonzero erased
  have length : work.sampled.entries.length = n := by
    simpa only [PackedSumcheckSubclaim.Query.length_toList, NativeGoldNttRelationSampling.Compression.pairs,
      List.length_map] using (congrArg List.length sampled).symm
  have inside : round.val < work.sampled.entries.length := by rw [length]; exact round.isLt
  let entry := work.sampled.entries[round.val]
  have found : work.sampled.entries[round.val]? = some entry := List.getElem?_eq_getElem inside
  have pair : query.toList[round.val]? = some (NativeGoldPackedMeaning.pairValue
      (ctx.input.parameters 3).width.val entry.2) := by
    rw [sampled, NativeGoldNttRelationSampling.Compression.pairs, List.getElem?_map, List.getElem?_map, found,
      Option.map_some, Option.map_some]
  obtain ⟨_, _, checked, first⟩ := compression_first_read program ctx single memory world
    work progress computed observed positive entry (List.mem_of_getElem? found)
  have origin := program_origin ctx single memory world work (.done progress) computed
  have trace := NativeGoldKeySwitchSampling.compress_trace (ctx.input.parameters 3).width ctx.fieldFuel
    (ctx.input.parameters 3).numVariables.val ⟨work.bound.parent, []⟩ world
  obtain ⟨prior, priorEntries, _, requested, extension⟩ := trace.entry_parent work.sampled origin.2.1
    round.val entry (Nat.zero_le _) found
  obtain ⟨remaining, incoming, current, folded, atPair, nonzeroIncoming, eliminated⟩ :=
    query.erasesAt_prefix _ round erasure
  have currentEq := Option.some.inj (atPair.symm.trans pair)
  have prefixMatrices : query.toList.take round.val =
      prior.pairs.map (NativeGoldPackedMeaning.pairValue (ctx.input.parameters 3).width.val) := by
    simp only [sampled, NativeGoldNttRelationSampling.Compression.pairs, priorEntries, ← List.map_take]
  rw [prefixMatrices] at folded
  rw [currentEq] at eliminated
  exact ⟨round, entry, erasure, found, pair, checked, prior, remaining, incoming, priorEntries,
    requested, extension, folded, nonzeroIncoming, eliminated, first⟩

end
end FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInput
