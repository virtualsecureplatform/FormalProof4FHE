module
public import FormalProof4FHE.HasteBoots.NativeGoldAccumulatorProgram
public import FormalProof4FHE.HasteBoots.NativeGoldLinearFrameSize
public import FormalProof4FHE.HasteBoots.NativeGoldBatchCheckedFrames
public import FormalProof4FHE.HasteBoots.NativePrimeIndexExtension
import all Init.Data.String.Defs
@[expose] public section

/-! Original endpoint/source binding, accumulator lane challenges and all
accepted batches extend the real parent. Each source retains its own actual
query family and original ordered proof, alias and memory handoff. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldAccumulatorTranscriptExtension
open NativeGoldAccumulatorProgram (Context Prepared Queries)
open NativeGoldAccumulatorWire (Shape Bound)
open NativeGoldNttRelationSampling (Compression Result)
open NativeGoldNttRelationOpenings (Call Progress)
open NativeLookupRequestWire (Row)
open NativePrefixCodec (Vector)
open NativeTranscript (Transcript utf8)
open NativeTranscriptExtension (Extends)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

theorem payload_length (shape : Shape) (initial final : Row) (keys : Vector NativeCanonicalLookupWire.Source) :
    (NativeGoldAccumulatorWire.payload shape initial final keys).length ≤ 54+9*(initial.val.length+final.val.length)+128*keys.val.length := by
  have polynomial := NativeUsizeMessage.encode_length shape.polynomialSize
  have rounds := NativeUsizeMessage.encode_length shape.rounds
  have padded := NativeUsizeMessage.encode_length shape.paddedRounds
  have first := CheckedPcsMetadataSize.row_length initial
  have last := CheckedPcsMetadataSize.row_length final
  have sources := NativeGoldLinearFrameSize.keys_length keys
  change (NativeUsizeMessage.encode shape.polynomialSize ++ (NativeUsizeMessage.encode shape.rounds ++ NativeUsizeMessage.encode shape.paddedRounds) ++
    (NativeLookupRequestWire.rowCodec.encode initial ++ (NativeLookupRequestWire.rowCodec.encode final ++
      (NativePrefixCodec.vector (NativePrefixCodec.product NativeByteCodec.digest NativeByteCodec.digest)).encode keys))).length ≤ _
  simp only [List.length_append]
  omega

private theorem binding_frame (ctx : Context) (world : World) (bound : Bound)
    (executed : (run (NativeGoldAccumulatorWire.binding ctx.parent ctx.shape ctx.initial ctx.final ctx.sources) world).run.1 = some bound)
    (polynomial : ctx.shape.polynomialSize.val ≤ 1024) : bound.parent = NativeTranscript.absorb ctx.parent 1 (utf8 "packed accumulator canonical linkage v1")
      (NativeGoldAccumulatorWire.payload ctx.shape ctx.initial ctx.final bound.keys) ∧
    TranscriptFrame.Valid ⟨1, utf8 "packed accumulator canonical linkage v1",
      NativeGoldAccumulatorWire.payload ctx.shape ctx.initial ctx.final bound.keys⟩ := by
  have original := NativeGoldAccumulatorWire.binding_origin ctx.parent ctx.shape ctx.initial ctx.final ctx.sources world bound executed
  have valid := original.2.1
  simp only [NativeGoldAccumulatorWire.valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,and_assoc] at valid
  have count := NativeSharedLookupParent.contexts_length NativeGoldBlockCode.description.row ctx.sources.val world bound.keys.val original.2.2.1
  have size := payload_length ctx.shape ctx.initial ctx.final bound.keys
  refine ⟨original.2.2.2, ?_⟩
  constructor
  · change (utf8 "packed accumulator canonical linkage v1").length < TranscriptFrame.lengthLimit
    decide +kernel
  · exact lt_of_le_of_lt (show (NativeGoldAccumulatorWire.payload ctx.shape ctx.initial ctx.final bound.keys).length ≤ 37814 by omega)
      (by decide +kernel : 37814 < TranscriptFrame.lengthLimit)

theorem binding (ctx : Context) (world : World) (bound : Bound)
    (executed : (run (NativeGoldAccumulatorWire.binding ctx.parent ctx.shape ctx.initial ctx.final ctx.sources) world).run.1 = some bound)
    (polynomial : ctx.shape.polynomialSize.val ≤ 1024) : Extends ctx.parent bound.parent := by
  obtain ⟨same, valid⟩ := binding_frame ctx world bound executed polynomial
  rw [same]
  exact NativeTranscriptExtension.absorb _ 1 _ _ valid

private theorem compression_using {width : NativeUsizeMessage.Usize} {fuel : ℕ} {world : World} {count : ℕ}
    {before : Compression} {result : Result} {log : List NativeTranscript.Observation}
    (trace : NativeGoldAccumulatorSampling.Trace width fuel world count before result log)
    (relation : Transcript → Transcript → Prop) (refl : ∀ state, relation state state)
    (trans : ∀ {first middle last}, relation first middle → relation middle last → relation first last)
    (collect : ∀ parent state next,
      (run (NativePrimeRequest.request NativeFields.goldilocksModulus fuel parent .vector
        (utf8 "accumulator independent lane challenges") width) world).run.1 = .finished state next → relation parent next) :
    ∀ after, result = .done after → relation before.parent after.parent := by
  induction trace with
  | done before => intro after same; cases same; exact refl _
  | stopped remaining before status log executed result stopped =>
      intro after done
      cases computed : NativeGoldNttRelationSampling.step before (NativeGoldAccumulatorSampling.request width before.parent) status <;> simp_all
  | passed remaining before next status log later result executed advanced tail ih =>
      intro after done
      obtain ⟨state,parent,pair,statusAt,_,same⟩ := NativeGoldNttRelationSampling.step_spec before next _ status advanced
      have collected := (congrArg Prod.fst executed).trans statusAt
      have extended := collect before.parent state parent collected
      have first : relation before.parent next.parent := by rw [same]; exact extended
      exact trans first (ih after done)

theorem compression_trace {width : NativeUsizeMessage.Usize} {fuel : ℕ} {world : World} {count : ℕ}
    {before : Compression} {result : Result} {log : List NativeTranscript.Observation}
    (trace : NativeGoldAccumulatorSampling.Trace width fuel world count before result log) :
    ∀ after, result = .done after → Extends before.parent after.parent :=
  compression_using trace Extends Extends.refl Extends.trans (fun parent state next collected =>
    NativePrimeIndexExtension.prime_finished NativeFields.goldilocksModulus fuel parent .vector
      (utf8 "accumulator independent lane challenges") width world (by decide +kernel) state next collected)

theorem compression (width : NativeUsizeMessage.Usize) (fuel count : ℕ) (before : Compression) (world : World) (after : Compression)
    (executed : (run (NativeGoldAccumulatorSampling.compress width fuel count before) world).run.1 = .done after) :
    Extends before.parent after.parent :=
  compression_trace (NativeGoldAccumulatorSampling.compress_trace width fuel count before world) after executed

theorem calls_small (ctx : Context) (queries : Queries)
    (sources : ∀ source ∈ ctx.sources.val, source.parameters.width.val ≤ 4 ∧ source.parameters.numVariables.val ≤ 21)
    (counts : ∀ family ∈ queries.packed.val, family.val.length ≤ 2^21) :
    ∀ call ∈ NativeGoldAccumulatorProgram.calls ctx queries,
      call.source.parameters.width.val ≤ 4 ∧ call.source.parameters.numVariables.val ≤ 21 ∧ call.query.val.length ≤ 2^21 := by
  intro call member
  obtain ⟨entry,member,same⟩ := List.mem_map.mp member
  have raw := List.mem_map_of_mem (f := Prod.fst) member
  rw [List.zipIdx_map_fst] at raw
  have paired := List.of_mem_zip (List.of_mem_zip (List.of_mem_zip raw).1).1
  rw [← same]
  exact ⟨(sources _ paired.1).1,(sources _ paired.1).2,counts _ paired.2⟩

private theorem openings_using {Memory : Type} {tables : NativeGoldBlockCode.Tables} {fieldFuel : ℕ}
    {choose : NativeGoldBatchPcsProgram.Scheduler Memory} {workerFuel : ℕ} {world : World}
    {calls : List Call} {before : Progress Memory} {result : NativeGoldNttRelationOpenings.Result Memory}
    {log : List NativeTranscript.Observation}
    (trace : NativeGoldAccumulatorOpenings.Trace tables fieldFuel choose workerFuel world calls before result log)
    (small : ∀ call ∈ calls, call.source.parameters.width.val ≤ 4 ∧ call.source.parameters.numVariables.val ≤ 21 ∧ call.query.val.length ≤ 2^21)
    (relation : Transcript → Transcript → Prop) (refl : ∀ state, relation state state)
    (trans : ∀ {first middle last}, relation first middle → relation middle last → relation first last)
    (accept : ∀ ctx work (memory : Memory) (completion : NativeGoldBatchPcsProgram.Completion Memory work.jobs.length)
      (next : Transcript),
      (run (NativeGoldBatchPcsProgram.program ctx choose workerFuel memory) world).run.1 = .completed work completion →
      completion.status = .accepted next → ctx.parameters.width.val ≤ 4 → ctx.parameters.numVariables.val ≤ 21 →
      ctx.queries.val.length ≤ 2^21 → relation ctx.parent next) :
    ∀ after, result = .done after → relation before.parent after.parent := by
  induction trace with
  | done before => intro after same; cases same; exact refl _
  | stopped => intro after impossible; cases impossible
  | passed call rest before next outcome observed result later executed advanced tail ih =>
      intro after done
      obtain ⟨work,completion,parent,sameOutcome,accepted,nextAt⟩ := NativeGoldNttRelationOpenings.advance_spec before call outcome next advanced
      have completed := (congrArg Prod.fst executed).trans sameOutcome
      have bounds := small call List.mem_cons_self
      have extension := accept (call.context tables fieldFuel before.parent)
        work before.memory completion parent completed accepted bounds.1 bounds.2.1 bounds.2.2
      have first : relation before.parent next.parent := by rw [nextAt]; exact extension
      exact trans first (ih (fun selected member => small selected (List.mem_cons_of_mem call member)) after done)

theorem openings_trace {Memory : Type} {tables : NativeGoldBlockCode.Tables} {fieldFuel : ℕ}
    {choose : NativeGoldBatchPcsProgram.Scheduler Memory} {workerFuel : ℕ} {world : World}
    {calls : List Call} {before : Progress Memory} {result : NativeGoldNttRelationOpenings.Result Memory}
    {log : List NativeTranscript.Observation}
    (trace : NativeGoldAccumulatorOpenings.Trace tables fieldFuel choose workerFuel world calls before result log)
    (small : ∀ call ∈ calls, call.source.parameters.width.val ≤ 4 ∧ call.source.parameters.numVariables.val ≤ 21 ∧ call.query.val.length ≤ 2^21) :
    ∀ after, result = .done after → Extends before.parent after.parent :=
  openings_using trace small Extends Extends.refl Extends.trans
    (fun ctx work memory completion next computed accepted width arity count =>
      NativeGoldBatchCheckedFrames.accepted_extension ctx choose workerFuel memory world work completion
        computed next accepted width arity count)

theorem program {Memory : Type} (ctx : Context) (choose : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (work : Prepared) (progress : Progress Memory)
    (executed : (run (NativeGoldAccumulatorProgram.program ctx choose memory) world).run.1 = .verification work (.done progress))
    (polynomial : ctx.shape.polynomialSize.val ≤ 1024) (rows : NativeGoldAccumulatorWire.rowVariables ctx.shape ≤ 21)
    (sources : ∀ source ∈ ctx.sources.val, source.parameters.width.val ≤ 4 ∧ source.parameters.numVariables.val ≤ 21) :
    Extends ctx.parent progress.parent := by
  have facts := NativeGoldAccumulatorProgram.initialized ctx choose memory world work progress executed
  have bound := binding ctx world work.queries.bound facts.origin.bound polynomial
  have sampled := compression work.queries.bound.first.parameters.width ctx.fieldFuel work.queries.bound.first.parameters.numVariables.val
    ⟨work.queries.bound.parent,[]⟩ world work.queries.compression facts.origin.sampled
  have counts : ∀ family ∈ work.queries.packed.val, family.val.length ≤ 2^21 := by
    intro family member
    have length : family.val.length ∈ work.queries.packed.val.map (fun family => family.val.length) := List.mem_map_of_mem member
    rw [facts.queryCounts] at length
    simp only [List.mem_cons,List.not_mem_nil,or_false] at length
    rcases length with same | same | same | same | same | same | same <;> omega
  have trace := NativeGoldAccumulatorOpenings.loop_trace ctx.tables ctx.fieldFuel choose ctx.workerFuel
    (NativeGoldAccumulatorProgram.calls ctx work.queries) ⟨work.queries.compression.parent,memory,[]⟩ world
  have opened := openings_trace trace (calls_small ctx work.queries sources counts) progress facts.origin.opened
  exact bound.trans (sampled.trans opened)

open NativeTranscriptFraming (AvoidingExtension)

private theorem avoiding_refl (marker : TranscriptFrame.Frame) (state : Transcript) : AvoidingExtension marker state state :=
  ⟨[], by simp, by simp [TranscriptFrame.encodeMany], rfl, by simp⟩

theorem program_avoiding {Memory : Type} (ctx : Context) (choose : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (work : Prepared) (progress : Progress Memory)
    (executed : (run (NativeGoldAccumulatorProgram.program ctx choose memory) world).run.1 = .verification work (.done progress))
    (polynomial : ctx.shape.polynomialSize.val ≤ 1024) (rows : NativeGoldAccumulatorWire.rowVariables ctx.shape ≤ 21)
    (sources : ∀ source ∈ ctx.sources.val, source.parameters.width.val ≤ 4 ∧ source.parameters.numVariables.val ≤ 21)
    (marker : TranscriptFrame.Frame) (bindingLabel : marker.label ≠ utf8 "packed accumulator canonical linkage v1")
    (safe : NativeGoldBatchTranscriptExtension.Marker marker) :
    AvoidingExtension marker ctx.parent progress.parent := by
  have facts := NativeGoldAccumulatorProgram.initialized ctx choose memory world work progress executed
  obtain ⟨boundAt, valid⟩ := binding_frame ctx world work.queries.bound facts.origin.bound polynomial
  have bound : AvoidingExtension marker ctx.parent work.queries.bound.parent := by
    rw [boundAt]
    exact AvoidingExtension.absorb marker _ ⟨1, utf8 "packed accumulator canonical linkage v1", _⟩ valid
      (fun same => bindingLabel (congrArg (·.label) same))
  let first := work.queries.bound.first.parameters
  have sampling := NativeGoldAccumulatorSampling.compress_trace first.width ctx.fieldFuel first.numVariables.val
    ⟨work.queries.bound.parent, []⟩ world
  have sampled := compression_using sampling (AvoidingExtension marker) (avoiding_refl marker) AvoidingExtension.trans
    (fun parent state next collected => NativePrimeIndexExtension.prime_finished_avoiding marker NativeFields.goldilocksModulus
      ctx.fieldFuel parent .vector (utf8 "accumulator independent lane challenges") first.width world (by decide +kernel)
      (safe.2 _ (by simp)) (safe.2 _ (by simp))
      (by rw [safe.1]; decide) (by rw [safe.1]; decide) state next collected)
    work.queries.compression facts.origin.sampled
  have counts : ∀ family ∈ work.queries.packed.val, family.val.length ≤ 2^21 := by
    intro family member
    have length : family.val.length ∈ work.queries.packed.val.map (fun family => family.val.length) := List.mem_map_of_mem member
    rw [facts.queryCounts] at length
    simp only [List.mem_cons,List.not_mem_nil,or_false] at length
    rcases length with same | same | same | same | same | same | same <;> omega
  have trace := NativeGoldAccumulatorOpenings.loop_trace ctx.tables ctx.fieldFuel choose ctx.workerFuel
    (NativeGoldAccumulatorProgram.calls ctx work.queries) ⟨work.queries.compression.parent,memory,[]⟩ world
  have opened := openings_using trace (calls_small ctx work.queries sources counts) (AvoidingExtension marker)
    (avoiding_refl marker) AvoidingExtension.trans
    (fun pcs work memory completion next computed accepted width arity count =>
      NativeGoldBatchCheckedFrames.accepted_avoiding pcs choose ctx.workerFuel memory world work completion
        computed next accepted width arity count marker safe)
    progress facts.origin.opened
  exact bound.trans (sampled.trans opened)

end
end FormalProof4FHE.HasteBoots.NativeGoldAccumulatorTranscriptExtension
