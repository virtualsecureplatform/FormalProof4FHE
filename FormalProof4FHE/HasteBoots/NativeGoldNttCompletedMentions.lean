module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsMonomialPublicSource
import all Init.Data.String.Defs
@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeGoldNttCompletedMentions
open NativeTranscriptExtension (Extends)
open NativeTranscriptFraming (Framed)
open NativeParentLedger (direct)
open OracleProgram (run)
noncomputable section

theorem evaluation {M : Type} (ctx : NativeGoldNttRelationProgram.Context)
    (choose : NativeGoldBatchPcsProgram.Scheduler M) (memory : M) (world : InputIndexedOracle.World)
    (work : NativeGoldNttRelationSampling.Prepared) (progress : NativeGoldNttRelationOpenings.Progress M)
    (executed : (run (NativeGoldNttRelationProgram.program ctx choose memory) world).run.1 = .verification work (.done progress))
    (framed : Framed ctx.parent)
    (width : ctx.shape.width.val ≤ 4) (polynomial : ctx.shape.polynomialSize.val ≤ 1024)
    (co : ctx.coefficients.parameters.width.val ≤ 4 ∧ ctx.coefficients.parameters.numVariables.val ≤ 21)
    (ev : ctx.evaluations.parameters.width.val ≤ 4 ∧ ctx.evaluations.parameters.numVariables.val ≤ 21) :
    (work.bound.contexts.2,ctx.evaluations.root) ∈ direct progress.parent.input := by
  have runAt := NativeGoldNttRelationProgram.program_origin ctx choose memory world work _ executed
  have sampled := NativeGoldNttRelationSampling.program_origin _ _ _ _ _ _ _ world work runAt.sampled
  have original := NativeGoldNttRelationWire.binding_origin _ _ _ _ _ world work.bound sampled.1
  let msg := NativeGoldNttRelationWire.payload ctx.shape work.bound.root work.bound.contexts ctx.coefficients ctx.evaluations
  let frame : TranscriptFrame.Frame := ⟨1,NativeTranscript.utf8 "packed tensor NTT v2",msg⟩
  have appended : work.bound.parent.input = ctx.parent.input ++ TranscriptFrame.encode frame := congrArg NativeTranscript.Transcript.input original.2.2.2.2.2
  have valid : TranscriptFrame.Valid frame := ⟨by change (NativeTranscript.utf8 "packed tensor NTT v2").length < TranscriptFrame.lengthLimit; decide +kernel,lt_of_le_of_lt
    (NativeGoldNttTranscriptExtension.payload_length _ _ _ _ _) (by decide +kernel : 330 < TranscriptFrame.lengthLimit)⟩
  obtain ⟨frames,bytes,vs⟩ := framed
  have allValid : ∀ f ∈ frames++[frame], TranscriptFrame.Valid f := by
    intro f mem
    rcases List.mem_append.mp mem with old | last
    · exact vs f old
    · simpa only [List.mem_singleton.mp last] using valid
  have bytesAt : work.bound.parent.input = TranscriptFrame.encodeMany (frames++[frame]) := by
    rw [appended,bytes,NativeGoldNttCompressionLayout.encodeMany_append]
    simp [TranscriptFrame.encodeMany]
  have boundFramed : Framed work.bound.parent := ⟨_,bytesAt,allValid⟩
  have raw := NativeRootInputView.raw_complete _ allValid
  rw [←bytesAt] at raw
  have mentioned : (work.bound.contexts.2,ctx.evaluations.root) ∈ direct work.bound.parent.input := by
    rw [NativeParentLedger.direct,raw,Option.getD_some]
    apply (NativeRootInputView.recognized_sources _ frame (by simp) _
      (NativeGoldNttTranscriptExtension.binding_frame_sources _ _ _ _ _)).subset
    simp
  have request := NativeGoldNttRelationSampling.rowRequest_spec ctx.shape work.bound work.rows.request sampled.2.1
  have label : work.rows.request.label.length < TranscriptFrame.lengthLimit := by rw [request.2.1]; decide +kernel
  have rows := NativePrimeIndexExtension.prime_finished NativeFields.goldilocksModulus ctx.fieldFuel work.rows.request.before .vector
    work.rows.request.label work.rows.request.count world label work.rows.state work.rows.after sampled.2.2.1
  rw [request.1] at rows
  have checked := (NativeGoldNttRelationData.check_spec ctx.tables ctx.shape ctx.proof sampled.2.2.2.2.1).1
  have payload := NativeGoldNttTranscriptExtension.folded work.rows.after ctx.shape ctx.proof checked width polynomial
  have compressed := NativeGoldNttTranscriptExtension.compression ctx.shape ctx.fieldFuel (NativeGoldNttRelationWire.coefficientVariables ctx.shape)
    ⟨NativeGoldNttRelationWire.folded work.rows.after ctx.proof,[]⟩ world work.compression sampled.2.2.2.2.2.1
  have batches := NativeGoldNttCheckedFrames.program_extension ctx choose memory world work progress executed
    (width.trans (by decide +kernel : 4 ≤ 2^21)) co ev
  exact (NativeRootExtensionMentions.direct boundFramed (((rows.trans payload).trans compressed).trans batches)).subset mentioned

theorem trace {M : Type} {tables : NativeGoldBlockCode.Tables} {shape : NativeGoldNttRelationWire.Shape} {fuel worker : ℕ}
    {choose : NativeGoldBatchPcsProgram.Scheduler M} {world : InputIndexedOracle.World}
    {index : ℕ} {items : List NativeGoldPbsNttLoop.Item} {before : NativeGoldPbsNttLoop.Progress M}
    {out : NativeGoldPbsNttLoop.Result M} {log : List NativeTranscript.Observation}
    (traceAt : NativeGoldPbsNttLoop.Trace tables shape fuel choose worker world index items before out log)
    (width : shape.width.val ≤ 4) (polynomial : shape.polynomialSize.val ≤ 1024)
    (small : ∀ item ∈ items,
      (item.1.1.parameters.width.val ≤ 4 ∧ item.1.1.parameters.numVariables.val ≤ 21) ∧
      (item.1.2.parameters.width.val ≤ 4 ∧ item.1.2.parameters.numVariables.val ≤ 21))
    (framed : Framed before.parent)
    (already : ∀ r ∈ before.receipts, (r.work.bound.contexts.2,r.call.evaluations.root) ∈ direct before.parent.input) :
    ∀ final, out = .done final → ∀ r ∈ final.receipts, (r.work.bound.contexts.2,r.call.evaluations.root) ∈ direct final.parent.input := by
  induction traceAt with
  | done index before => intro final eq; cases eq; exact already
  | stopped => intro final eq; cases eq
  | passed index item rest before after outcome log result later executed advanced tail ih =>
    obtain ⟨work,completion,sameOutcome,sameAfter⟩ := NativeGoldPbsNttLoop.advance_spec before _ outcome after advanced
    have checked := (congrArg Prod.fst executed).trans sameOutcome
    have pars := small item List.mem_cons_self
    let ctx := (⟨index,item.1.1,item.1.2,item.2⟩ : NativeGoldPbsNttLoop.Call).context tables shape fuel worker before.parent
    have ext := NativeGoldNttFullExtension.program ctx choose before.memory world work completion checked width polynomial pars.1 pars.2
    apply ih (fun v mem => small v (List.mem_cons_of_mem _ mem))
    · rw [sameAfter]; exact NativeTranscriptFraming.of_extension framed ext
    · rw [sameAfter]
      intro r member
      rcases List.mem_append.mp member with old | next
      · exact (NativeRootExtensionMentions.direct framed ext).subset (already r old)
      · cases List.mem_singleton.mp next
        exact evaluation ctx choose before.memory world work completion checked framed width polynomial pars.1 pars.2

end
end FormalProof4FHE.HasteBoots.NativeGoldNttCompletedMentions
