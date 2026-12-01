module
public import FormalProof4FHE.HasteBoots.NativeGoldNttTranscriptExtension
public import FormalProof4FHE.HasteBoots.NativeGoldNttCheckedFrames
public import FormalProof4FHE.HasteBoots.NativeGoldPbsNttLoop
public import FormalProof4FHE.HasteBoots.NativeGoldBatchSourceRisk
@[expose] public section

/-! Compose actual NTT sampling and both checked batch calls, then retain
the native sequential children's returned parents and attacker memories. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldNttFullExtension
open NativeGoldNttRelationWire (Shape)
open NativeGoldBlockCode (Tables)
open NativeTranscriptExtension (Extends)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

theorem program {Memory : Type} (ctx : NativeGoldNttRelationProgram.Context)
    (choose : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (work : NativeGoldNttRelationSampling.Prepared) (progress : NativeGoldNttRelationOpenings.Progress Memory)
    (executed : (run (NativeGoldNttRelationProgram.program ctx choose memory) world).run.1 = .verification work (.done progress))
    (width : ctx.shape.width.val ≤ 4) (polynomial : ctx.shape.polynomialSize.val ≤ 1024)
    (co : ctx.coefficients.parameters.width.val ≤ 4 ∧ ctx.coefficients.parameters.numVariables.val ≤ 21)
    (ev : ctx.evaluations.parameters.width.val ≤ 4 ∧ ctx.evaluations.parameters.numVariables.val ≤ 21) :
    Extends ctx.parent progress.parent := by
  have origin := NativeGoldNttRelationProgram.program_origin ctx choose memory world work (.done progress) executed
  have sampling := NativeGoldNttTranscriptExtension.prepared ctx.tables ctx.parent ctx.shape ctx.coefficients ctx.evaluations ctx.proof
    ctx.fieldFuel world work origin.sampled width polynomial
  have batches := NativeGoldNttCheckedFrames.program_extension ctx choose memory world work progress executed
    (width.trans (by decide +kernel : 4 ≤ 2^21)) co ev
  exact sampling.trans batches

theorem program_avoiding {Memory : Type} (ctx : NativeGoldNttRelationProgram.Context)
    (choose : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (work : NativeGoldNttRelationSampling.Prepared) (progress : NativeGoldNttRelationOpenings.Progress Memory)
    (executed : (run (NativeGoldNttRelationProgram.program ctx choose memory) world).run.1 = .verification work (.done progress))
    (width : ctx.shape.width.val ≤ 4) (polynomial : ctx.shape.polynomialSize.val ≤ 1024)
    (co : ctx.coefficients.parameters.width.val ≤ 4 ∧ ctx.coefficients.parameters.numVariables.val ≤ 21)
    (ev : ctx.evaluations.parameters.width.val ≤ 4 ∧ ctx.evaluations.parameters.numVariables.val ≤ 21)
    (marker : TranscriptFrame.Frame) (samplingSafe : NativeGoldNttTranscriptExtension.Marker marker)
    (batchSafe : NativeGoldBatchTranscriptExtension.Marker marker) :
    NativeTranscriptFraming.AvoidingExtension marker ctx.parent progress.parent := by
  have origin := NativeGoldNttRelationProgram.program_origin ctx choose memory world work (.done progress) executed
  exact (NativeGoldNttTranscriptExtension.prepared_avoiding ctx.tables ctx.parent ctx.shape ctx.coefficients
    ctx.evaluations ctx.proof ctx.fieldFuel world work origin.sampled width polynomial marker samplingSafe).trans
    (NativeGoldNttCheckedFrames.program_avoiding ctx choose memory world work progress executed
      (width.trans (by decide +kernel : 4 ≤ 2^21)) co ev marker batchSafe)

/-- Within a framed NTT child, the coefficient batch uses the actual
compression parent and fits the native batch binding frame. -/
theorem coefficient_framed {Memory : Type} (ctx : NativeGoldNttRelationProgram.Context)
    (choose : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (work : NativeGoldNttRelationSampling.Prepared) (progress : NativeGoldNttRelationOpenings.Progress Memory)
    (executed : (run (NativeGoldNttRelationProgram.program ctx choose memory) world).run.1 = .verification work (.done progress))
    (width : ctx.shape.width.val ≤ 4) (polynomial : ctx.shape.polynomialSize.val ≤ 1024)
    (co : ctx.coefficients.parameters.width.val ≤ 4 ∧ ctx.coefficients.parameters.numVariables.val ≤ 21)
    (ev : ctx.evaluations.parameters.width.val ≤ 4 ∧ ctx.evaluations.parameters.numVariables.val ≤ 21)
    (framed : NativeTranscriptFraming.Framed ctx.parent)
    (receipt : NativeGoldNttRelationOpenings.Receipt Memory) (member : receipt ∈ progress.receipts)
    (first : receipt.call.index = 0) :
    NativeGoldBatchSourceRisk.Framed (receipt.call.context ctx.tables ctx.fieldFuel receipt.before) := by
  have origin := NativeGoldNttRelationProgram.program_origin ctx choose memory world work (.done progress) executed
  have sampling := NativeGoldNttTranscriptExtension.prepared ctx.tables ctx.parent ctx.shape ctx.coefficients ctx.evaluations ctx.proof
    ctx.fieldFuel world work origin.sampled width polynomial
  have traced := NativeGoldNttRelationOpenings.loop_trace ctx.tables work.obligations.queries ctx.fieldFuel choose ctx.workerFuel 0
    (NativeGoldNttRelationProgram.items ctx work) ⟨work.compression.parent,memory,[]⟩ world
  have opened : (run (NativeGoldNttRelationOpenings.loop ctx.tables work.obligations.queries ctx.fieldFuel choose ctx.workerFuel 0
    (NativeGoldNttRelationProgram.items ctx work) ⟨work.compression.parent,memory,[]⟩) world).run.1 = .done progress := origin.opened
  rw [opened] at traced
  have parent := traced.first_parent receipt member (by simp) first
  obtain ⟨frames, bytes, valid⟩ := NativeTranscriptFraming.of_extension framed sampling
  have domain := (NativeGoldNttCheckedFrames.receipt_domain ctx choose memory world work progress executed
    (width.trans (by decide +kernel : 4 ≤ 2^21)) co ev receipt member).1.1
  exact ⟨frames, by change receipt.before.input = _; rw [parent, bytes], valid, domain⟩


private theorem trace_parents_using {Memory : Type} {tables : Tables} {shape : Shape} {fieldFuel : ℕ}
    {choose : NativeGoldBatchPcsProgram.Scheduler Memory} {workerFuel : ℕ} {world : World}
    {index : ℕ} {items : List NativeGoldPbsNttLoop.Item} {before : NativeGoldPbsNttLoop.Progress Memory}
    {result : NativeGoldPbsNttLoop.Result Memory} {log : List NativeTranscript.Observation}
    (trace : NativeGoldPbsNttLoop.Trace tables shape fieldFuel choose workerFuel world index items before result log)
    (width : shape.width.val ≤ 4) (polynomial : shape.polynomialSize.val ≤ 1024)
    (small : ∀ item ∈ items,
      (item.1.1.parameters.width.val ≤ 4 ∧ item.1.1.parameters.numVariables.val ≤ 21) ∧
      (item.1.2.parameters.width.val ≤ 4 ∧ item.1.2.parameters.numVariables.val ≤ 21))
    (relation : NativeTranscript.Transcript → NativeTranscript.Transcript → Prop)
    (refl : ∀ state, relation state state)
    (trans : ∀ {first middle last}, relation first middle → relation middle last → relation first last)
    (verify : ∀ ctx (memory : Memory) work progress,
      (run (NativeGoldNttRelationProgram.program ctx choose memory) world).run.1 = .verification work (.done progress) →
      ctx.shape.width.val ≤ 4 → ctx.shape.polynomialSize.val ≤ 1024 →
      (ctx.coefficients.parameters.width.val ≤ 4 ∧ ctx.coefficients.parameters.numVariables.val ≤ 21) →
      (ctx.evaluations.parameters.width.val ≤ 4 ∧ ctx.evaluations.parameters.numVariables.val ≤ 21) →
      relation ctx.parent progress.parent) :
    ∀ after, result = .done after → relation before.parent after.parent ∧
      ∀ receipt ∈ after.receipts, receipt ∉ before.receipts → relation before.parent receipt.before := by
  induction trace with
  | done index before =>
    intro after same
    cases same
    exact ⟨refl _, fun _ member fresh => (fresh member).elim⟩
  | stopped => intro after impossible; cases impossible
  | passed index item rest before after outcome log result later executed advanced tail ih =>
    intro final done
    obtain ⟨work,completion,sameOutcome,sameAfter⟩ := NativeGoldPbsNttLoop.advance_spec before _ outcome after advanced
    have completed := (congrArg Prod.fst executed).trans sameOutcome
    have bounds := small item (by simp)
    have extension := verify ((⟨index,item.1.1,item.1.2,item.2⟩ : NativeGoldPbsNttLoop.Call).context tables shape fieldFuel workerFuel before.parent)
      before.memory work completion completed width polynomial bounds.1 bounds.2
    have first : relation before.parent after.parent := by rw [sameAfter]; exact extension
    have suffix := ih (fun value member => small value (List.mem_cons_of_mem item member)) final done
    refine ⟨trans first suffix.1, ?_⟩
    intro receipt member fresh
    by_cases earlier : receipt ∈ after.receipts
    · rw [sameAfter, List.mem_append] at earlier
      rcases earlier with inherited | current
      · exact (fresh inherited).elim
      · cases List.mem_singleton.mp current
        exact refl _
    · exact trans first (suffix.2 receipt member earlier)

theorem trace_parents {Memory : Type} {tables : Tables} {shape : Shape} {fieldFuel : ℕ}
    {choose : NativeGoldBatchPcsProgram.Scheduler Memory} {workerFuel : ℕ} {world : World}
    {index : ℕ} {items : List NativeGoldPbsNttLoop.Item} {before : NativeGoldPbsNttLoop.Progress Memory}
    {result : NativeGoldPbsNttLoop.Result Memory} {log : List NativeTranscript.Observation}
    (trace : NativeGoldPbsNttLoop.Trace tables shape fieldFuel choose workerFuel world index items before result log)
    (width : shape.width.val ≤ 4) (polynomial : shape.polynomialSize.val ≤ 1024)
    (small : ∀ item ∈ items,
      (item.1.1.parameters.width.val ≤ 4 ∧ item.1.1.parameters.numVariables.val ≤ 21) ∧
      (item.1.2.parameters.width.val ≤ 4 ∧ item.1.2.parameters.numVariables.val ≤ 21)) :
    ∀ after, result = .done after → Extends before.parent after.parent ∧
      ∀ receipt ∈ after.receipts, receipt ∉ before.receipts → Extends before.parent receipt.before :=
  trace_parents_using trace width polynomial small Extends Extends.refl Extends.trans
    (fun ctx memory work progress executed width polynomial co ev =>
      program ctx choose memory world work progress executed width polynomial co ev)

theorem trace {Memory : Type} {tables : Tables} {shape : Shape} {fieldFuel : ℕ}
    {choose : NativeGoldBatchPcsProgram.Scheduler Memory} {workerFuel : ℕ} {world : World}
    {index : ℕ} {items : List NativeGoldPbsNttLoop.Item} {before : NativeGoldPbsNttLoop.Progress Memory}
    {result : NativeGoldPbsNttLoop.Result Memory} {log : List NativeTranscript.Observation}
    (trace : NativeGoldPbsNttLoop.Trace tables shape fieldFuel choose workerFuel world index items before result log)
    (width : shape.width.val ≤ 4) (polynomial : shape.polynomialSize.val ≤ 1024)
    (small : ∀ item ∈ items,
      (item.1.1.parameters.width.val ≤ 4 ∧ item.1.1.parameters.numVariables.val ≤ 21) ∧
      (item.1.2.parameters.width.val ≤ 4 ∧ item.1.2.parameters.numVariables.val ≤ 21)) :
    ∀ after, result = .done after → Extends before.parent after.parent :=
  fun after done => (trace_parents trace width polynomial small after done).1

theorem loop {Memory : Type} (tables : Tables) (shape : Shape) (fieldFuel : ℕ)
    (choose : NativeGoldBatchPcsProgram.Scheduler Memory) (workerFuel index : ℕ) (items : List NativeGoldPbsNttLoop.Item)
    (before : NativeGoldPbsNttLoop.Progress Memory) (world : World) (after : NativeGoldPbsNttLoop.Progress Memory)
    (executed : (run (NativeGoldPbsNttLoop.loop tables shape fieldFuel choose workerFuel index items before) world).run.1 = .done after)
    (width : shape.width.val ≤ 4) (polynomial : shape.polynomialSize.val ≤ 1024)
    (small : ∀ item ∈ items,
      (item.1.1.parameters.width.val ≤ 4 ∧ item.1.1.parameters.numVariables.val ≤ 21) ∧
      (item.1.2.parameters.width.val ≤ 4 ∧ item.1.2.parameters.numVariables.val ≤ 21)) :
    Extends before.parent after.parent :=
  trace (NativeGoldPbsNttLoop.loop_trace tables shape fieldFuel choose workerFuel index items before world) width polynomial small after executed

theorem loop_avoiding {Memory : Type} (tables : Tables) (shape : Shape) (fieldFuel : ℕ)
    (choose : NativeGoldBatchPcsProgram.Scheduler Memory) (workerFuel index : ℕ) (items : List NativeGoldPbsNttLoop.Item)
    (before : NativeGoldPbsNttLoop.Progress Memory) (world : World) (after : NativeGoldPbsNttLoop.Progress Memory)
    (executed : (run (NativeGoldPbsNttLoop.loop tables shape fieldFuel choose workerFuel index items before) world).run.1 = .done after)
    (width : shape.width.val ≤ 4) (polynomial : shape.polynomialSize.val ≤ 1024)
    (small : ∀ item ∈ items,
      (item.1.1.parameters.width.val ≤ 4 ∧ item.1.1.parameters.numVariables.val ≤ 21) ∧
      (item.1.2.parameters.width.val ≤ 4 ∧ item.1.2.parameters.numVariables.val ≤ 21))
    (marker : TranscriptFrame.Frame) (samplingSafe : NativeGoldNttTranscriptExtension.Marker marker)
    (batchSafe : NativeGoldBatchTranscriptExtension.Marker marker) :
    NativeTranscriptFraming.AvoidingExtension marker before.parent after.parent :=
  (trace_parents_using (NativeGoldPbsNttLoop.loop_trace tables shape fieldFuel choose workerFuel index items before world)
    width polynomial small (NativeTranscriptFraming.AvoidingExtension marker)
    (fun _ => ⟨[], by simp, by simp [TranscriptFrame.encodeMany], rfl, by simp⟩)
    NativeTranscriptFraming.AvoidingExtension.trans
    (fun ctx memory work progress computed width polynomial co ev =>
      program_avoiding ctx choose memory world work progress computed width polynomial co ev marker samplingSafe batchSafe)
    after executed).1

end
end FormalProof4FHE.HasteBoots.NativeGoldNttFullExtension
