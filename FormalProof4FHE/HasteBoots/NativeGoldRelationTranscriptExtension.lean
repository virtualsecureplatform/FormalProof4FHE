module
public import FormalProof4FHE.HasteBoots.NativeGoldSingleZeroTranscriptExtension
public import FormalProof4FHE.HasteBoots.NativeGoldSingleZeroMarkerExtension
public import FormalProof4FHE.HasteBoots.NativeGoldPcsCheckedFrames
public import FormalProof4FHE.HasteBoots.NativeGoldRelationVerification
import all Init.Data.String.Defs
@[expose] public section

/-! Original source preflight, single ZeroCheck, terminal binding and every
actual accepted single PCS call preserve the same-world relation parent.
Checked dimensions supply all raw message bounds. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldRelationTranscriptExtension
open NativeGoldRelationVerification (Context)
open NativeGoldPackedShape (Shape)
open NativeGoldPackedZeroWire (First)
open NativeGoldSingleZeroFrameBounds (Small)
open NativeGoldRelationOpenings (Trace Item Call Progress Result)
open NativeGoldBlockCode (Tables)
open NativeTranscript (Transcript utf8)
open NativeTranscriptExtension (Extends)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

private theorem digests_length (values : NativePrefixCodec.Vector NativeRootMessage.Digest) :
    (NativeGoldRelationPreflight.digestVector.encode values).length ≤ 9+64*values.val.length := by
  have body := CheckedPcsMetadataSize.flatMap_length_le NativeByteCodec.digest.encode values.val 64 (by
    intro value _
    change (List.ofFn value).length ≤ 64
    simp)
  have header := NativeUsizeMessage.encode_length (⟨values.val.length,values.property⟩ : NativeUsizeMessage.Usize)
  change (NativeUsizeMessage.encode ⟨values.val.length,values.property⟩ ++ values.val.flatMap NativeByteCodec.digest.encode).length ≤ _
  rw [List.length_append]
  omega

theorem values_fit (values : First) (count : values.val.length ≤ 2^21)
    (widths : ∀ row ∈ values.val, row.val.length ≤ 4) :
    (NativeGoldPackedZeroWire.firstCodec.encode values).length < TranscriptFrame.lengthLimit := by
  have body := CheckedPcsMetadataSize.flatMap_length_le NativeLookupRequestWire.rowCodec.encode values.val 45 (by
    intro row member
    have length := CheckedPcsMetadataSize.row_length row
    have width := widths row member
    omega)
  have total := Nat.mul_le_mul_left 45 count
  have header := NativeUsizeMessage.encode_length (⟨values.val.length,values.property⟩ : NativeUsizeMessage.Usize)
  apply lt_of_le_of_lt (show _ ≤ 9+45*2^21 from ?_) (by decide +kernel : 9+45*2^21 < TranscriptFrame.lengthLimit)
  change (NativeUsizeMessage.encode ⟨values.val.length,values.property⟩ ++ values.val.flatMap NativeLookupRequestWire.rowCodec.encode).length ≤ _
  rw [List.length_append]
  omega

private theorem preflight_frame (ctx : Context) (world : World) (before : Transcript) (prepared : NativeGoldRelationPreflight.Prepared)
    (executed : (run (NativeGoldRelationPreflight.begin NativeGoldBlockCode.description.row ctx.parent ctx.shape ctx.sources
      ctx.proof.values ctx.proof.openings.val.length) world).run.1 = (before,some prepared))
    (small : Small ctx.shape) (factors : ctx.shape.numFactors.val ≤ 2^21) : ∃ message : InputIndexedOracle.Input,
      prepared.parent = NativeTranscript.absorb ctx.parent 1 (utf8 "HasteBoots canonical packed relation v2") message ∧
      TranscriptFrame.Valid ⟨1, utf8 "HasteBoots canonical packed relation v2", message⟩ := by
  have original := NativeGoldRelationPreflight.begin_origin NativeGoldBlockCode.description.row ctx.parent ctx.shape ctx.sources
    ctx.proof.values ctx.proof.openings.val.length world before prepared executed
  have checked := (NativeGoldRelationPreflight.initialCheck_iff ctx.shape ctx.sources ctx.proof.values ctx.proof.openings.val.length).mp original.1
  have count := NativeSharedLookupParent.contexts_length NativeGoldBlockCode.description.row ctx.sources.val world prepared.keys.val original.2.2.1
  have contexts := digests_length (NativeGoldRelationPreflight.contexts prepared.keys)
  have roots := digests_length (NativeGoldRelationPreflight.roots prepared.keys)
  have contextCount : (NativeGoldRelationPreflight.contexts prepared.keys).val.length = prepared.keys.val.length := by
    simp only [NativeGoldRelationPreflight.contexts,List.length_map]
  have rootCount : (NativeGoldRelationPreflight.roots prepared.keys).val.length = prepared.keys.val.length := by
    simp only [NativeGoldRelationPreflight.roots,List.length_map]
  rw [contextCount] at contexts
  rw [rootCount] at roots
  have shape := NativeGoldSingleZeroFrameBounds.shape_size ctx.shape small
  have keys : prepared.keys.val.length ≤ 2^21 := by rw [count,checked.2.2.1]; exact factors
  have total := Nat.mul_le_mul_left 64 keys
  refine ⟨_, original.2.2.2.1, ?_⟩
  constructor
  · change (utf8 "HasteBoots canonical packed relation v2").length < TranscriptFrame.lengthLimit
    decide +kernel
  · apply lt_of_le_of_lt (show _ ≤ 54+(9243+128)*2^21 from ?_)
      (by decide +kernel : 54+(9243+128)*2^21 < TranscriptFrame.lengthLimit)
    change (NativeGoldPackedShape.shapeCodec.encode ctx.shape ++
      (NativeGoldRelationPreflight.digestVector.encode (NativeGoldRelationPreflight.contexts prepared.keys) ++
        NativeGoldRelationPreflight.digestVector.encode (NativeGoldRelationPreflight.roots prepared.keys))).length ≤ _
    simp only [List.length_append]
    omega

private theorem terminal_frame (parent : Transcript) (shape : Shape) (claim : NativeGoldPackedZeroVerifier.Subclaim)
    (values : First) (bound : Transcript)
    (executed : NativeGoldRelationTerminal.terminal parent shape claim values = some bound)
    (width : shape.width.val ≤ 4) (factors : shape.numFactors.val ≤ 2^21) : ∃ message : InputIndexedOracle.Input,
      bound = NativeTranscript.absorb parent 1 (utf8 "packed relation terminal values") message ∧
      TranscriptFrame.Valid ⟨1, utf8 "packed relation terminal values", message⟩ := by
  have original := NativeGoldRelationTerminal.terminal_spec parent bound shape claim values executed
  obtain ⟨actual,_,_,count,rows,_⟩ := NativeGoldPackedTerminal.accepted shape claim values.val original.1
  refine ⟨_, original.2, ?_⟩
  exact ⟨by change (utf8 "packed relation terminal values").length < TranscriptFrame.lengthLimit; decide +kernel,
    values_fit values (count.le.trans factors) (fun row member => (rows row member).le.trans width)⟩

theorem preflight (ctx : Context) (world : World) (before : Transcript) (prepared : NativeGoldRelationPreflight.Prepared)
    (executed : (run (NativeGoldRelationPreflight.begin NativeGoldBlockCode.description.row ctx.parent ctx.shape ctx.sources
      ctx.proof.values ctx.proof.openings.val.length) world).run.1 = (before,some prepared))
    (small : Small ctx.shape) (factors : ctx.shape.numFactors.val ≤ 2^21) : Extends ctx.parent prepared.parent := by
  obtain ⟨message, same, valid⟩ := preflight_frame ctx world before prepared executed small factors
  rw [same]
  exact NativeTranscriptExtension.absorb _ 1 _ message valid

theorem terminal (parent : Transcript) (shape : Shape) (claim : NativeGoldPackedZeroVerifier.Subclaim)
    (values : First) (bound : Transcript)
    (executed : NativeGoldRelationTerminal.terminal parent shape claim values = some bound)
    (width : shape.width.val ≤ 4) (factors : shape.numFactors.val ≤ 2^21) : Extends parent bound := by
  obtain ⟨message, same, valid⟩ := terminal_frame parent shape claim values bound executed width factors
  rw [same]
  exact NativeTranscriptExtension.absorb _ 1 _ message valid

private theorem openings_trace_using {Memory : Type} {tables : Tables} {query : NativeGoldPcsWire.Query} {fieldFuel : ℕ}
    {choose : NativeGoldPcsProgram.Scheduler Memory} {workerFuel : ℕ} {world : World}
    {index : ℕ} {items : List Item} {before : Progress Memory} {result : Result Memory} {log : List NativeTranscript.Observation}
    (trace : Trace tables query fieldFuel choose workerFuel world index items before result log)
    (small : ∀ item ∈ items, item.1.1.parameters.width.val ≤ 4 ∧ item.1.1.parameters.numVariables.val ≤ 21)
    (relation : Transcript → Transcript → Prop) (refl : ∀ state, relation state state)
    (trans : ∀ {first middle last}, relation first middle → relation middle last → relation first last)
    (accept : ∀ ctx work (memory : Memory) (completion : NativeGoldPcsAcceptance.Completion Memory work.jobs.length)
      (next : Transcript),
      (run (NativeGoldPcsProgram.program ctx choose workerFuel memory) world).run.1 = .completed work completion →
      completion.status = .accepted next → ctx.parameters.width.val ≤ 4 → ctx.parameters.numVariables.val ≤ 21 →
      relation ctx.transcript next) :
    ∀ after, result = .done after → relation before.parent after.parent := by
  induction trace with
  | done index before => intro after same; cases same; exact refl _
  | stopped => intro after impossible; cases impossible
  | passed index item rest before after outcome log result later executed advanced tail ih =>
    intro final done
    obtain ⟨work,completion,next,sameOutcome,accepted,sameAfter⟩ := NativeGoldRelationOpenings.advance_spec before _ outcome after advanced
    have completed := (congrArg Prod.fst executed).trans sameOutcome
    have bounds := small item (by simp)
    have extension := accept
      ((⟨index,item.1.1,query,item.1.2,item.2⟩ : Call).context tables fieldFuel before.parent)
      work before.memory completion next completed accepted bounds.1 bounds.2
    have first : relation before.parent after.parent := by rw [sameAfter]; exact extension
    exact trans first (ih (fun value member => small value (List.mem_cons_of_mem item member)) final done)

theorem openings_trace {Memory : Type} {tables : Tables} {query : NativeGoldPcsWire.Query} {fieldFuel : ℕ}
    {choose : NativeGoldPcsProgram.Scheduler Memory} {workerFuel : ℕ} {world : World}
    {index : ℕ} {items : List Item} {before : Progress Memory} {result : Result Memory} {log : List NativeTranscript.Observation}
    (trace : Trace tables query fieldFuel choose workerFuel world index items before result log)
    (small : ∀ item ∈ items, item.1.1.parameters.width.val ≤ 4 ∧ item.1.1.parameters.numVariables.val ≤ 21) :
    ∀ after, result = .done after → Extends before.parent after.parent :=
  openings_trace_using trace small Extends Extends.refl Extends.trans
    (fun ctx work memory completion next computed accepted width arity =>
      NativeGoldPcsCheckedFrames.accepted_extension ctx choose workerFuel memory world work completion computed next accepted width arity)

theorem openings_trace_avoiding {Memory : Type} {tables : Tables} {query : NativeGoldPcsWire.Query} {fieldFuel : ℕ}
    {choose : NativeGoldPcsProgram.Scheduler Memory} {workerFuel : ℕ} {world : World}
    {index : ℕ} {items : List Item} {before : Progress Memory} {result : Result Memory} {log : List NativeTranscript.Observation}
    (trace : Trace tables query fieldFuel choose workerFuel world index items before result log)
    (small : ∀ item ∈ items, item.1.1.parameters.width.val ≤ 4 ∧ item.1.1.parameters.numVariables.val ≤ 21)
    (marker : TranscriptFrame.Frame) (safe : NativeGoldPcsTranscriptExtension.Marker marker) :
    ∀ after, result = .done after → NativeTranscriptFraming.AvoidingExtension marker before.parent after.parent :=
  openings_trace_using trace small (NativeTranscriptFraming.AvoidingExtension marker)
    (fun state => ⟨[], by simp, by simp [TranscriptFrame.encodeMany], rfl, by simp⟩)
    NativeTranscriptFraming.AvoidingExtension.trans
    (fun ctx work memory completion next computed accepted width arity => by
      rw [(NativeGoldPcsProgram.accepted_flags ctx choose workerFuel memory world work completion computed next accepted).2.2]
      have original := (NativeGoldPcsProgram.completed_origin ctx choose workerFuel memory world work completion computed).prepared
      exact NativeGoldPcsTranscriptExtension.prepared_avoiding ctx world work original
        (NativeGoldPcsCheckedFrames.prepared_domain ctx world work original width arity) marker safe)

theorem program {Memory : Type} (ctx : Context) (choose : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (prepared : NativeGoldRelationPreflight.Prepared) (machine : NativeGoldSingleZeroVerifier.Machine)
    (claim : NativeGoldPackedZeroVerifier.Subclaim) (query : NativeGoldPcsWire.Query) (bound : Transcript) (progress : Progress Memory)
    (executed : (run (NativeGoldRelationVerification.program ctx choose memory) world).run.1 =
      .verification prepared machine claim query bound (.done progress))
    (small : Small ctx.shape) (factors : ctx.shape.numFactors.val ≤ 2^21)
    (sources : ∀ source ∈ ctx.sources.val, source.parameters.width.val ≤ 4 ∧ source.parameters.numVariables.val ≤ 21) :
    Extends ctx.parent progress.parent := by
  obtain ⟨before,preparedAt,machineAt,_,terminalAt,_,opened⟩ := NativeGoldRelationVerification.program_origin ctx choose memory world
    prepared machine claim query bound (.done progress) executed
  have preflight := preflight ctx world before prepared preparedAt small factors
  have zero : Extends prepared.parent machine.inner.state.transcript := by
    rw [machineAt]
    exact NativeGoldSingleZeroTranscriptExtension.execute_extension prepared.parent ctx.shape ctx.proof.zero ctx.zeroFuel world small
  have terminal := terminal machine.inner.state.transcript ctx.shape claim ctx.proof.values bound terminalAt small.1 factors
  have trace := NativeGoldRelationOpenings.loop_trace ctx.tables query ctx.fieldFuel choose ctx.workerFuel 0
    (NativeGoldRelationVerification.items ctx) ⟨bound,memory,[]⟩ world
  have calls : ∀ item ∈ NativeGoldRelationVerification.items ctx,
      item.1.1.parameters.width.val ≤ 4 ∧ item.1.1.parameters.numVariables.val ≤ 21 := by
    intro item member
    exact sources item.1.1 (List.of_mem_zip (List.of_mem_zip member).1).1
  have openings := openings_trace trace calls progress opened
  exact preflight.trans (zero.trans (terminal.trans openings))

theorem program_avoiding {Memory : Type} (ctx : Context) (choose : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (prepared : NativeGoldRelationPreflight.Prepared) (machine : NativeGoldSingleZeroVerifier.Machine)
    (claim : NativeGoldPackedZeroVerifier.Subclaim) (query : NativeGoldPcsWire.Query) (bound : Transcript) (progress : Progress Memory)
    (executed : (run (NativeGoldRelationVerification.program ctx choose memory) world).run.1 =
      .verification prepared machine claim query bound (.done progress))
    (small : Small ctx.shape) (factors : ctx.shape.numFactors.val ≤ 2^21)
    (sources : ∀ source ∈ ctx.sources.val, source.parameters.width.val ≤ 4 ∧ source.parameters.numVariables.val ≤ 21)
    (marker : TranscriptFrame.Frame)
    (preflightLabel : marker.label ≠ utf8 "HasteBoots canonical packed relation v2")
    (terminalLabel : marker.label ≠ utf8 "packed relation terminal values")
    (zeroSafe : NativeGoldSingleZeroMarkerExtension.Marker marker) (pcsSafe : NativeGoldPcsTranscriptExtension.Marker marker) :
    NativeTranscriptFraming.AvoidingExtension marker ctx.parent progress.parent := by
  obtain ⟨before,preparedAt,machineAt,_,terminalAt,_,opened⟩ := NativeGoldRelationVerification.program_origin ctx choose memory world
    prepared machine claim query bound (.done progress) executed
  obtain ⟨preflightBytes, preflightAt, preflightValid⟩ := preflight_frame ctx world before prepared preparedAt small factors
  have preflight : NativeTranscriptFraming.AvoidingExtension marker ctx.parent prepared.parent := by
    rw [preflightAt]
    exact NativeTranscriptFraming.AvoidingExtension.absorb marker _
      ⟨1, utf8 "HasteBoots canonical packed relation v2", preflightBytes⟩ preflightValid
      (fun same => preflightLabel (congrArg (·.label) same))
  have zero : NativeTranscriptFraming.AvoidingExtension marker prepared.parent machine.inner.state.transcript := by
    rw [machineAt]
    exact NativeGoldSingleZeroMarkerExtension.execute_avoiding prepared.parent ctx.shape ctx.proof.zero ctx.zeroFuel world small marker zeroSafe
  obtain ⟨terminalBytes, terminalParent, terminalValid⟩ := terminal_frame machine.inner.state.transcript ctx.shape
    claim ctx.proof.values bound terminalAt small.1 factors
  have terminal : NativeTranscriptFraming.AvoidingExtension marker machine.inner.state.transcript bound := by
    rw [terminalParent]
    exact NativeTranscriptFraming.AvoidingExtension.absorb marker _
      ⟨1, utf8 "packed relation terminal values", terminalBytes⟩ terminalValid
      (fun same => terminalLabel (congrArg (·.label) same))
  have trace := NativeGoldRelationOpenings.loop_trace ctx.tables query ctx.fieldFuel choose ctx.workerFuel 0
    (NativeGoldRelationVerification.items ctx) ⟨bound,memory,[]⟩ world
  have calls : ∀ item ∈ NativeGoldRelationVerification.items ctx,
      item.1.1.parameters.width.val ≤ 4 ∧ item.1.1.parameters.numVariables.val ≤ 21 := by
    intro item member
    exact sources item.1.1 (List.of_mem_zip (List.of_mem_zip member).1).1
  have openings := openings_trace_avoiding trace calls marker pcsSafe progress opened
  exact preflight.trans (zero.trans (terminal.trans openings))

end
end FormalProof4FHE.HasteBoots.NativeGoldRelationTranscriptExtension
