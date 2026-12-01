module
public import FormalProof4FHE.HasteBoots.NativeGoldAccumulatorSampling
public import FormalProof4FHE.HasteBoots.NativeGoldAccumulatorOpenings
@[expose] public section

/-! Canonical accumulator verification: original binding, complete base
query, computed source query families, proof dimensions, local checks, then
seven ordered batch PCS calls. No independent endpoint or query certificate
is input. Analysis suspension is distinct from native identity rejection. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldAccumulatorProgram
open NativeGoldAccumulatorWire (Shape Proof Bound)
open NativeGoldAccumulatorChecks (Expected)
open NativeGoldNttRelationSampling (Compression)
open NativeGoldNttRelationOpenings (Call Progress Result Receipt Checked)
open NativeGoldCoefficientsQuery (Pair)
open NativeGoldBlockCode (Tables Stored)
open NativeSharedLookupParent (Oracle)
open NativePrefixCodec (Vector)
open NativeLookupRequestWire (Row)
open NativeGoldPcsWire (Query)
open NativeTranscript (Transcript)
open InputIndexedOracle (World)
open OracleProgram (Program bind run)
noncomputable section

structure Context where
  tables : Tables
  parent : Transcript
  shape : Shape
  initial : Row
  final : Row
  sources : Vector (Oracle Stored)
  proof : Proof
  fieldFuel : ℕ
  workerFuel : ℕ
structure Queries where
  bound : Bound
  compression : Compression
  raw : List (List (List Pair))
  packed : Vector (Vector Query)
structure Prepared where
  queries : Queries
  expected : Expected
def queryProgram (ctx : Context) (bound : Bound) :=
  NativeGoldAccumulatorSampling.compress bound.first.parameters.width ctx.fieldFuel bound.first.parameters.numVariables.val ⟨bound.parent,[]⟩
def proofCounts (ctx : Context) (queries : Queries) : Bool :=
  decide (ctx.proof.values.val.length = 7 ∧ ctx.proof.openings.val.length = 7) &&
    (ctx.proof.values.val.zip queries.packed.val).all (fun pair =>
      decide (pair.1.val.length = pair.2.val.length) && pair.1.val.all (fun row => decide (row.val.length = queries.bound.first.parameters.width.val)))
def calls (ctx : Context) (work : Queries) : List Call :=
  ((((ctx.sources.val.zip work.packed.val).zip ctx.proof.values.val).zip ctx.proof.openings.val).zipIdx 0).map
    (fun item => ⟨item.2,item.1.1.1.1,item.1.1.1.2,item.1.1.2,item.1.2⟩)
def openings {Memory : Type} (ctx : Context) (work : Prepared) (choose : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory) :=
  NativeGoldAccumulatorOpenings.loop ctx.tables ctx.fieldFuel choose ctx.workerFuel (calls ctx work.queries)
    ⟨work.queries.compression.parent,memory,[]⟩
inductive Outcome (Memory : Type) where
  | bindingRejected
  | sampling (bound : Bound) (result : NativeGoldNttRelationSampling.Result)
  | queriesUnavailable (bound : Bound) (compression : Compression)
  | countsRejected (queries : Queries)
  | expectedUnavailable (queries : Queries)
  | checksUnavailable (work : Prepared)
  | identityRejected (work : Prepared)
  | verification (work : Prepared) (result : Result Memory)
def afterBase {Memory : Type} (ctx : Context) (bound : Bound) (choose : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory) :
    NativeGoldNttRelationSampling.Result → Program (Outcome Memory)
  | .done compression => match NativeGoldAccumulatorQueries.families ctx.shape bound.first.parameters.width compression.pairs with
      | none => .pure (.queriesUnavailable bound compression)
      | some raw => match NativeGoldAccumulatorQueries.packed raw with
          | none => .pure (.queriesUnavailable bound compression)
          | some packed =>
              let queries : Queries := ⟨bound,compression,raw,packed⟩
              if proofCounts ctx queries then
                match NativeGoldAccumulatorChecks.prepare ctx.shape ctx.initial ctx.final compression.pairs ctx.proof.values with
                | none => .pure (.expectedUnavailable queries)
                | some expected =>
                    let work : Prepared := ⟨queries,expected⟩
                    match NativeGoldAccumulatorChecks.check expected ctx.proof.values with
                    | none => .pure (.checksUnavailable work)
                    | some false => .pure (.identityRejected work)
                    | some true => bind (openings ctx work choose memory) (fun result => .pure (.verification work result))
              else .pure (.countsRejected queries)
  | result => .pure (.sampling bound result)
def program {Memory : Type} (ctx : Context) (choose : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory) : Program (Outcome Memory) :=
  bind (NativeGoldAccumulatorWire.binding ctx.parent ctx.shape ctx.initial ctx.final ctx.sources) (fun bound => match bound with
    | none => .pure .bindingRejected
    | some bound => bind (queryProgram ctx bound) (afterBase ctx bound choose memory))

theorem after_origin {Memory : Type} (ctx : Context) (bound : Bound) (choose : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory)
    (sampled : NativeGoldNttRelationSampling.Result) (world : World) (work : Prepared) (result : Result Memory)
    (computed : (run (afterBase ctx bound choose memory sampled) world).run.1 = .verification work result) :
    work.queries.bound = bound ∧ sampled = .done work.queries.compression ∧
      NativeGoldAccumulatorQueries.families ctx.shape bound.first.parameters.width work.queries.compression.pairs = some work.queries.raw ∧
      NativeGoldAccumulatorQueries.packed work.queries.raw = some work.queries.packed ∧ proofCounts ctx work.queries = true ∧
      NativeGoldAccumulatorChecks.prepare ctx.shape ctx.initial ctx.final work.queries.compression.pairs ctx.proof.values = some work.expected ∧
      NativeGoldAccumulatorChecks.check work.expected ctx.proof.values = some true ∧
      (run (openings ctx work choose memory) world).run.1 = result := by
  cases sampled with
  | suspended _ _ _ _ => cases computed
  | invalid _ _ => cases computed
  | done compression =>
      unfold afterBase at computed
      cases familiesAt : NativeGoldAccumulatorQueries.families ctx.shape bound.first.parameters.width compression.pairs with
      | none => simp only [familiesAt,run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
      | some raw =>
          simp only [familiesAt] at computed
          cases packedAt : NativeGoldAccumulatorQueries.packed raw with
          | none => simp only [packedAt,run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
          | some packed =>
              simp only [packedAt] at computed
              split at computed
              · rename_i counts
                cases expectedAt : NativeGoldAccumulatorChecks.prepare ctx.shape ctx.initial ctx.final compression.pairs ctx.proof.values with
                | none => simp only [expectedAt,run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
                | some expected =>
                    simp only [expectedAt] at computed
                    cases checked : NativeGoldAccumulatorChecks.check expected ctx.proof.values with
                    | none => simp only [checked,run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
                    | some accepted =>
                        cases accepted with
                        | false => simp only [checked,run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
                        | true =>
                            simp only [checked,OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure] at computed
                            cases computed
                            exact ⟨rfl,rfl,familiesAt,packedAt,counts,expectedAt,checked,rfl⟩
              · cases computed

structure Origin {Memory : Type} (ctx : Context) (choose : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory)
    (world : World) (work : Prepared) (result : Result Memory) : Prop where
  bound : (run (NativeGoldAccumulatorWire.binding ctx.parent ctx.shape ctx.initial ctx.final ctx.sources) world).run.1 = some work.queries.bound
  sampled : (run (queryProgram ctx work.queries.bound) world).run.1 = .done work.queries.compression
  families : NativeGoldAccumulatorQueries.families ctx.shape work.queries.bound.first.parameters.width work.queries.compression.pairs = some work.queries.raw
  packed : NativeGoldAccumulatorQueries.packed work.queries.raw = some work.queries.packed
  counts : proofCounts ctx work.queries = true
  expected : NativeGoldAccumulatorChecks.prepare ctx.shape ctx.initial ctx.final work.queries.compression.pairs ctx.proof.values = some work.expected
  checked : NativeGoldAccumulatorChecks.check work.expected ctx.proof.values = some true
  opened : (run (openings ctx work choose memory) world).run.1 = result
theorem program_origin {Memory : Type} (ctx : Context) (choose : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory)
    (world : World) (work : Prepared) (result : Result Memory)
    (computed : (run (program ctx choose memory) world).run.1 = .verification work result) : Origin ctx choose memory world work result := by
  simp only [program,OracleProgram.run_bind,ObservationReplay.run_bind] at computed
  cases boundAt : (run (NativeGoldAccumulatorWire.binding ctx.parent ctx.shape ctx.initial ctx.final ctx.sources) world).run.1 with
  | none => simp only [boundAt,run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
  | some bound =>
      simp only [boundAt,OracleProgram.run_bind,ObservationReplay.run_bind] at computed
      have facts := after_origin ctx bound choose memory _ world work result computed
      refine ⟨boundAt.trans (congrArg some facts.1.symm),?_,?_,facts.2.2.2.1,facts.2.2.2.2.1,facts.2.2.2.2.2.1,facts.2.2.2.2.2.2.1,facts.2.2.2.2.2.2.2⟩
      · simpa only [facts.1] using facts.2.1
      · simpa only [facts.1] using facts.2.2.1

private theorem counts_of_related (raw : List (List (List Pair))) (rows : List (NativePrefixCodec.Vector Query))
    (related : List.Forall₂ (fun family queries => List.Forall₂ (fun raw query => query.models = raw) family queries.val) raw rows) :
    rows.map (fun family => family.val.length) = raw.map List.length := by
  induction related with
  | nil => rfl
  | cons head tail ih => simp only [List.map_cons,head.length_eq,ih]
theorem packed_counts (raw : List (List (List Pair))) (packed : Vector (Vector Query)) (computed : NativeGoldAccumulatorQueries.packed raw = some packed) :
    packed.val.map (fun family => family.val.length) = raw.map List.length :=
  counts_of_related _ _ (NativeGoldAccumulatorQueries.packed_spec raw packed computed)
private theorem related_widths {width : ℕ} {values : List NativeLookupRequestWire.Table} {queries : List (NativePrefixCodec.Vector Query)}
    (related : List.Forall₂ (fun table family => table.val.length = family.val.length ∧ ∀ row ∈ table.val, row.val.length = width) values queries) :
    ∀ table ∈ values, ∀ row ∈ table.val, row.val.length = width := by
  induction related with
  | nil => simp
  | cons head tail ih =>
      intro table member
      rcases List.mem_cons.mp member with same | member
      · subst table; exact head.2
      · exact ih table member
theorem proofCounts_widths (ctx : Context) (queries : Queries) (count : queries.packed.val.length = 7) (computed : proofCounts ctx queries = true) :
    ∀ table ∈ ctx.proof.values.val, ∀ row ∈ table.val, row.val.length = queries.bound.first.parameters.width.val := by
  simp only [proofCounts,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at computed
  apply related_widths
  apply List.forall₂_iff_zip.mpr
  exact ⟨computed.1.1.trans count.symm,fun member => computed.2 _ member⟩
structure Facts {Memory : Type} (ctx : Context) (choose : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory)
    (world : World) (work : Prepared) (progress : Progress Memory) : Prop where
  origin : Origin ctx choose memory world work (.done progress)
  draws : work.queries.compression.entries.length = work.queries.bound.first.parameters.numVariables.val
  checked : ∀ entry ∈ work.queries.compression.entries, NativeGoldNttRelationSampling.Checked ctx.fieldFuel world entry
  requests : ∀ entry ∈ work.queries.compression.entries,
    entry.1.request.label = NativeTranscript.utf8 "accumulator independent lane challenges" ∧ entry.1.request.count = work.queries.bound.first.parameters.width
  queryCounts : work.queries.packed.val.map (fun family => family.val.length) = [NativeGoldAccumulatorWire.rowVariables ctx.shape+3,1,3,2,1,1,1]
  width : work.expected.width.val = work.queries.bound.first.parameters.width.val
  lanes : ∀ i < work.expected.width.val, NativeGoldAccumulatorChecks.LaneFacts work.expected ctx.proof.values i
  calls : progress.receipts.map Receipt.call = calls ctx work.queries
  receipts : ∀ receipt ∈ progress.receipts, Checked ctx.tables ctx.fieldFuel choose ctx.workerFuel world receipt
theorem initialized {Memory : Type} (ctx : Context) (choose : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory)
    (world : World) (work : Prepared) (progress : Progress Memory)
    (computed : (run (program ctx choose memory) world).run.1 = .verification work (.done progress)) : Facts ctx choose memory world work progress := by
  have origin := program_origin ctx choose memory world work (.done progress) computed
  have trace := NativeGoldAccumulatorSampling.compress_trace work.queries.bound.first.parameters.width ctx.fieldFuel
    work.queries.bound.first.parameters.numVariables.val ⟨work.queries.bound.parent,[]⟩ world
  have draws := trace.completed work.queries.compression origin.sampled
  have requests := trace.requests work.queries.compression origin.sampled
  have opened := NativeGoldAccumulatorOpenings.loop_trace ctx.tables ctx.fieldFuel choose ctx.workerFuel (calls ctx work.queries)
    ⟨work.queries.compression.parent,memory,[]⟩ world
  have queryCounts := (packed_counts _ _ origin.packed).trans (NativeGoldAccumulatorQueries.families_counts _ _ _ _ origin.families)
  have queryLength : work.queries.packed.val.length = 7 := by
    have length := congrArg List.length queryCounts
    simpa only [List.length_map,List.length_cons,List.length_nil] using length
  have width := NativeGoldAccumulatorChecks.prepare_width _ _ _ _ _ _ _ (proofCounts_widths ctx work.queries queryLength origin.counts) origin.expected
  refine ⟨origin,by simpa using draws.1,?_,?_,queryCounts,width,NativeGoldAccumulatorChecks.check_spec _ _ origin.checked,?_,?_⟩
  · intro entry member
    rcases draws.2 entry member with impossible | checked
    · cases impossible
    · exact checked
  · intro entry member
    rcases requests entry member with impossible | requested
    · cases impossible
    · exact requested
  · simpa only [List.map_nil,List.nil_append] using opened.calls progress origin.opened
  · intro receipt member
    rcases opened.receipts progress origin.opened receipt member with impossible | checked
    · cases impossible
    · exact checked.1

theorem initialized_count {Memory : Type} (ctx : Context) (choose : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory)
    (world : World) (work : Prepared) (progress : Progress Memory)
    (computed : (run (program ctx choose memory) world).run.1 = .verification work (.done progress)) : progress.receipts.length = 7 := by
  have facts := initialized ctx choose memory world work progress computed
  have binding := NativeGoldAccumulatorWire.binding_origin ctx.parent ctx.shape ctx.initial ctx.final ctx.sources world work.queries.bound facts.origin.bound
  have valid := binding.2.1
  have sourceLength : ctx.sources.val.length = 7 := by
    simp only [NativeGoldAccumulatorWire.valid,Bool.and_eq_true,decide_eq_true_eq] at valid
    tauto
  have counts := facts.origin.counts
  simp only [proofCounts,Bool.and_eq_true,decide_eq_true_eq] at counts
  have queryLength : work.queries.packed.val.length = 7 := by
    have length := congrArg List.length facts.queryCounts
    simpa only [List.length_map,List.length_cons,List.length_nil] using length
  have length := congrArg List.length facts.calls
  simpa only [calls,List.length_map,List.length_zipIdx,List.length_zip,sourceLength,queryLength,counts.1.1,counts.1.2,Nat.min_self] using length

theorem program_log {Memory : Type} (ctx : Context) (choose : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory)
    (world : World) (work : Prepared) (result : Result Memory)
    (computed : (run (program ctx choose memory) world).run.1 = .verification work result) :
    (run (program ctx choose memory) world).run.2 =
      (run (NativeGoldAccumulatorWire.binding ctx.parent ctx.shape ctx.initial ctx.final ctx.sources) world).run.2 ++
        ((run (queryProgram ctx work.queries.bound) world).run.2 ++ (run (openings ctx work choose memory) world).run.2) := by
  rcases work with ⟨⟨bound,compression,raw,packed⟩,expected⟩
  have origin := program_origin ctx choose memory world ⟨⟨bound,compression,raw,packed⟩,expected⟩ result computed
  simp only [program,OracleProgram.run_bind,ObservationReplay.run_bind,origin.bound,origin.sampled,afterBase,origin.families,
    origin.packed,origin.counts,ite_true,origin.expected,origin.checked,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
theorem initialized_observed {Memory : Type} (ctx : Context) (choose : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory)
    (world : World) (work : Prepared) (progress : Progress Memory)
    (computed : (run (program ctx choose memory) world).run.1 = .verification work (.done progress)) :
    ∀ receipt ∈ progress.receipts,
      (run (NativeGoldBatchPcsProgram.program (receipt.call.context ctx.tables ctx.fieldFuel receipt.before) choose ctx.workerFuel receipt.memory) world).run.2.Sublist
        (run (program ctx choose memory) world).run.2 := by
  have origin := program_origin ctx choose memory world work (.done progress) computed
  have trace := NativeGoldAccumulatorOpenings.loop_trace ctx.tables ctx.fieldFuel choose ctx.workerFuel (calls ctx work.queries)
    ⟨work.queries.compression.parent,memory,[]⟩ world
  intro receipt member
  rcases trace.receipts progress origin.opened receipt member with impossible | checked
  · cases impossible
  · rw [program_log ctx choose memory world work (.done progress) computed]
    exact checked.2.trans ((List.sublist_append_right _ _).trans (List.sublist_append_right _ _))

end
end FormalProof4FHE.HasteBoots.NativeGoldAccumulatorProgram
