module
public import FormalProof4FHE.HasteBoots.NativeGoldLinearFrameSize
public import FormalProof4FHE.HasteBoots.NativeGoldLinearProgram
public import FormalProof4FHE.HasteBoots.NativeGoldRelationTranscriptExtension
public import FormalProof4FHE.HasteBoots.NativePrimeIndexExtension
import all Init.Data.String.Defs
@[expose] public section

/-! The native linear binding, common-query collector and accepted original
single PCS calls extend the real parent in the same oracle world. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldLinearTranscriptExtension
open NativeGoldLinearProgram (Context Prepared)
open NativeGoldNttRelationSampling (Compression Result)
open NativeTranscript (Transcript utf8)
open NativeTranscriptExtension (Extends)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

private theorem binding_frame (ctx : Context) (world : World) (bound : NativeGoldLinearWire.Bound)
    (executed : (run (NativeGoldLinearWire.binding ctx.parent ctx.sources ctx.relations) world).run.1 = some bound)
    (sources : ctx.sources.val.length ≤ 2^21) (relations : ctx.relations.val.length ≤ 2^21)
    (terms : ∀ relation ∈ ctx.relations.val, relation.val.length ≤ 1024) : bound.parent = NativeTranscript.absorb ctx.parent 1 (utf8 "packed canonical linear relations v1")
      (NativeGoldLinearWire.payload bound.keys ctx.relations) ∧
    TranscriptFrame.Valid ⟨1, utf8 "packed canonical linear relations v1",
      NativeGoldLinearWire.payload bound.keys ctx.relations⟩ := by
  have original := NativeGoldLinearWire.binding_origin ctx.parent ctx.sources ctx.relations world bound executed
  have count := NativeSharedLookupParent.contexts_length NativeGoldBlockCode.description.row ctx.sources.val world bound.keys.val original.2.2.1
  have size := NativeGoldLinearFrameSize.payload_length bound.keys ctx.relations 1024 terms
  have keys : bound.keys.val.length ≤ 2^21 := by rw [count]; exact sources
  have keySize := Nat.mul_le_mul_left 128 keys
  have relationSize := Nat.mul_le_mul_left (9+18*1024) relations
  refine ⟨original.2.2.2, ?_⟩
  constructor
  · change (utf8 "packed canonical linear relations v1").length < TranscriptFrame.lengthLimit
    decide +kernel
  · exact lt_of_le_of_lt (show (NativeGoldLinearWire.payload bound.keys ctx.relations).length ≤ 18+(128+9+18*1024)*2^21 by omega)
      (by decide +kernel : 18+(128+9+18*1024)*2^21 < TranscriptFrame.lengthLimit)

theorem binding (ctx : Context) (world : World) (bound : NativeGoldLinearWire.Bound)
    (executed : (run (NativeGoldLinearWire.binding ctx.parent ctx.sources ctx.relations) world).run.1 = some bound)
    (sources : ctx.sources.val.length ≤ 2^21) (relations : ctx.relations.val.length ≤ 2^21)
    (terms : ∀ relation ∈ ctx.relations.val, relation.val.length ≤ 1024) : Extends ctx.parent bound.parent := by
  obtain ⟨same, valid⟩ := binding_frame ctx world bound executed sources relations terms
  rw [same]
  exact NativeTranscriptExtension.absorb _ 1 _ _ valid

private theorem compression_using {width : NativeUsizeMessage.Usize} {fuel : ℕ} {world : World} {count : ℕ}
    {before : Compression} {result : Result} {log : List NativeTranscript.Observation}
    (trace : NativeGoldLinearSampling.Trace width fuel world count before result log)
    (relation : Transcript → Transcript → Prop) (refl : ∀ state, relation state state)
    (trans : ∀ {first middle last}, relation first middle → relation middle last → relation first last)
    (collect : ∀ parent state next,
      (run (NativePrimeRequest.request NativeFields.goldilocksModulus fuel parent .vector
        (utf8 "packed linear independent challenges") width) world).run.1 = .finished state next → relation parent next) :
    ∀ after, result = .done after → relation before.parent after.parent := by
  induction trace with
  | done before => intro after same; cases same; exact refl _
  | stopped remaining before status log executed result stopped =>
      intro after done
      cases computed : NativeGoldNttRelationSampling.step before (NativeGoldLinearSampling.request width before.parent) status <;> simp_all
  | passed remaining before next status log later result executed advanced tail ih =>
      intro after done
      obtain ⟨state,parent,pair,statusAt,_,same⟩ := NativeGoldNttRelationSampling.step_spec before next _ status advanced
      have collected := (congrArg Prod.fst executed).trans statusAt
      have extended := collect before.parent state parent collected
      have first : relation before.parent next.parent := by rw [same]; exact extended
      exact trans first (ih after done)

theorem compression_trace {width : NativeUsizeMessage.Usize} {fuel : ℕ} {world : World} {count : ℕ}
    {before : Compression} {result : Result} {log : List NativeTranscript.Observation}
    (trace : NativeGoldLinearSampling.Trace width fuel world count before result log) :
    ∀ after, result = .done after → Extends before.parent after.parent :=
  compression_using trace Extends Extends.refl Extends.trans (fun parent state next collected =>
    NativePrimeIndexExtension.prime_finished NativeFields.goldilocksModulus fuel parent .vector
      (utf8 "packed linear independent challenges") width world (by decide +kernel) state next collected)

theorem compression (width : NativeUsizeMessage.Usize) (fuel count : ℕ) (before : Compression) (world : World) (after : Compression)
    (executed : (run (NativeGoldLinearSampling.compress width fuel count before) world).run.1 = .done after) :
    Extends before.parent after.parent :=
  compression_trace (NativeGoldLinearSampling.compress_trace width fuel count before world) after executed

theorem program {Memory : Type} (ctx : Context) (choose : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (work : Prepared) (progress : NativeGoldRelationOpenings.Progress Memory)
    (executed : (run (NativeGoldLinearProgram.program ctx choose memory) world).run.1 = .verification work (.done progress))
    (sourceCount : ctx.sources.val.length ≤ 2^21) (relationCount : ctx.relations.val.length ≤ 2^21)
    (terms : ∀ relation ∈ ctx.relations.val, relation.val.length ≤ 1024)
    (sources : ∀ source ∈ ctx.sources.val, source.parameters.width.val ≤ 4 ∧ source.parameters.numVariables.val ≤ 21) :
    Extends ctx.parent progress.parent := by
  have original := NativeGoldLinearProgram.program_origin ctx choose memory world work (.done progress) executed
  have bound := binding ctx world work.bound original.1 sourceCount relationCount terms
  have sampled := compression work.bound.first.parameters.width ctx.fieldFuel work.bound.first.parameters.numVariables.val
    ⟨work.bound.parent,[]⟩ world work.compression original.2.1
  have trace := NativeGoldRelationOpenings.loop_trace ctx.tables work.query ctx.fieldFuel choose ctx.workerFuel 0
    (NativeGoldLinearProgram.items ctx) ⟨work.compression.parent,memory,[]⟩ world
  have calls : ∀ item ∈ NativeGoldLinearProgram.items ctx,
      item.1.1.parameters.width.val ≤ 4 ∧ item.1.1.parameters.numVariables.val ≤ 21 := by
    intro item member
    exact sources item.1.1 (List.of_mem_zip (List.of_mem_zip member).1).1
  have opened := NativeGoldRelationTranscriptExtension.openings_trace trace calls progress original.2.2.2.2.2
  exact bound.trans (sampled.trans opened)

theorem program_avoiding {Memory : Type} (ctx : Context) (choose : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (work : Prepared) (progress : NativeGoldRelationOpenings.Progress Memory)
    (executed : (run (NativeGoldLinearProgram.program ctx choose memory) world).run.1 = .verification work (.done progress))
    (sourceCount : ctx.sources.val.length ≤ 2^21) (relationCount : ctx.relations.val.length ≤ 2^21)
    (terms : ∀ relation ∈ ctx.relations.val, relation.val.length ≤ 1024)
    (sources : ∀ source ∈ ctx.sources.val, source.parameters.width.val ≤ 4 ∧ source.parameters.numVariables.val ≤ 21)
    (marker : TranscriptFrame.Frame) (bindingLabel : marker.label ≠ utf8 "packed canonical linear relations v1")
    (safe : NativeGoldPcsTranscriptExtension.Marker marker) :
    NativeTranscriptFraming.AvoidingExtension marker ctx.parent progress.parent := by
  have original := NativeGoldLinearProgram.program_origin ctx choose memory world work (.done progress) executed
  obtain ⟨boundAt, valid⟩ := binding_frame ctx world work.bound original.1 sourceCount relationCount terms
  have bound : NativeTranscriptFraming.AvoidingExtension marker ctx.parent work.bound.parent := by
    rw [boundAt]
    exact NativeTranscriptFraming.AvoidingExtension.absorb marker _ ⟨1, utf8 "packed canonical linear relations v1", _⟩ valid
      (fun same => bindingLabel (congrArg (·.label) same))
  let parameters := work.bound.first.parameters
  have sampling := NativeGoldLinearSampling.compress_trace parameters.width ctx.fieldFuel parameters.numVariables.val
    ⟨work.bound.parent, []⟩ world
  have sampled := compression_using sampling (NativeTranscriptFraming.AvoidingExtension marker)
    (fun _ => ⟨[], by simp, by simp [TranscriptFrame.encodeMany], rfl, by simp⟩)
    NativeTranscriptFraming.AvoidingExtension.trans
    (fun parent state next collected => NativePrimeIndexExtension.prime_finished_avoiding marker NativeFields.goldilocksModulus
      ctx.fieldFuel parent .vector (utf8 "packed linear independent challenges") parameters.width world (by decide +kernel)
      (safe.2 _ (by simp)) (safe.2 _ (by simp)) (by rw [safe.1]; decide) (by rw [safe.1]; decide) state next collected)
    work.compression original.2.1
  have trace := NativeGoldRelationOpenings.loop_trace ctx.tables work.query ctx.fieldFuel choose ctx.workerFuel 0
    (NativeGoldLinearProgram.items ctx) ⟨work.compression.parent,memory,[]⟩ world
  have calls : ∀ item ∈ NativeGoldLinearProgram.items ctx,
      item.1.1.parameters.width.val ≤ 4 ∧ item.1.1.parameters.numVariables.val ≤ 21 := by
    intro item member
    exact sources item.1.1 (List.of_mem_zip (List.of_mem_zip member).1).1
  have opened := NativeGoldRelationTranscriptExtension.openings_trace_avoiding trace calls marker safe progress original.2.2.2.2.2
  exact bound.trans (sampled.trans opened)

end
end FormalProof4FHE.HasteBoots.NativeGoldLinearTranscriptExtension
