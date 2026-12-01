module
public import FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseLineage
public import FormalProof4FHE.HasteBoots.NativeGoldLinearProgramViews
public import FormalProof4FHE.HasteBoots.QuotedReceiptFirstRead
@[expose] public section

/-! Actual original linear phases quote all earlier native receipts. At any
first positive read of a later phase, earlier consumed payloads are already
named unless the existing whole-program fresh-receipt event occurs. Native
phase order and first-read chronology are not equated. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldLinearProgramLineage
open NativeGoldLinearProgram (Context Prepared)
open NativeGoldLinearReaders (Reader)
open NativeGoldLinearReaderCuts (phase)
open NativeTranscript (Observation)
open NativeGoldRelationOpenings (Result)
open InputIndexedOracle (World)
open OracleProgram (Program run runPrefix)
noncomputable section

def Facts {A : Type} (program : Program A) (ctx : Context) (world : World) (work : Prepared) : Prop :=
  ∀ i j : Fin work.bound.first.parameters.numVariables.val,
    ∀ left : Reader work.bound.first.parameters.width ctx.fieldFuel world work.bound.parent work.compression (run program world).run.2 i.val,
    ∀ right : Reader work.bound.first.parameters.width ctx.fieldFuel world work.bound.parent work.compression (run program world).run.2 j.val,
    i.val < j.val →
      ReceiptFrameView.frame world left.entry.1.state.phase ∈ ReceiptFrameView.frames (phase right).pending.input ∧
      FieldConsumedReplay.Traced NativeFields.goldilocksModulus left.entry.1.state ∧
      Observation.output (NativeReceiptPrefixView.key left.entry.1.state.phase.consumed) 0
        (InputIndexedOracle.bytes world (NativeReceiptPrefixView.key left.entry.1.state.phase.consumed) 0 64) ∈ (run program world).run.2 ∧
      ∀ first : ProgramFirstStreamRead.First program world (phase right).pending.input,
        ¬ ProgramReceiptCoverage.Bad program world →
          left.entry.1.state.phase.consumed ∈ ReceiptPayloadView.payloads (runPrefix first.position program world).run.2

theorem within {A Memory : Type} (program : Program A) (ctx : Context) (choose : NativeGoldPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (work : Prepared) (result : Result Memory)
    (computed : (run (NativeGoldLinearProgram.program ctx choose memory) world).run.1 = .verification work result)
    (views : NativeGoldLinearProgramViews.Views program ctx world work) : Facts program ctx world work := by
  have original := NativeGoldLinearProgram.program_origin ctx choose memory world work result computed
  have trace := NativeGoldLinearSampling.compress_trace work.bound.first.parameters.width ctx.fieldFuel
    work.bound.first.parameters.numVariables.val ⟨work.bound.parent,[]⟩ world
  intro i j left right less
  have view := views.2 i left
  unfold NativeGoldLinearFrameView.fromInput at view
  obtain ⟨frames,decoded,_⟩ := Option.bind_eq_some_iff.mp view
  have framed := NativeTranscriptFraming.of_decode (phase left).pending frames decoded
  have quoted := NativeGoldLinearPhaseLineage.quoted trace work.compression original.2.1 left right (by simp) less framed
  have receipt := NativeGoldLinearPhaseLineage.receipt_output left
  exact ⟨quoted,NativeGoldLinearPhaseLineage.traced left,receipt,fun first safe =>
    QuotedReceiptFirstRead.named program world (phase right).pending.input left.entry.1.state.phase first quoted receipt safe⟩

theorem radix {A Memory : Type} (program : Program A) (ctx : NativeGoldRadixProgram.Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (reached : NativeGoldRadixProgram.Reached Memory) (result : NativeGoldLookupVerification.Outcome Memory)
    (computed : (run (NativeGoldRadixProgram.program ctx single batch memory) world).run.1 = .lookup reached result)
    (views : NativeGoldLinearProgramViews.Views program
      (NativeGoldRadixProgram.linearContext ctx reached.assembly reached.relations) world reached.linearWork) :
    Facts program (NativeGoldRadixProgram.linearContext ctx reached.assembly reached.relations) world reached.linearWork := by
  have original := NativeGoldRadixProgram.program_origin ctx single batch memory world reached result computed
  exact within program _ single _ world reached.linearWork (.done reached.linear) original.2.2.2.1 views


def Unnamed {A : Type} (program : Program A) (ctx : Context) (world : World) (work : Prepared) : Prop :=
  ∃ i j : Fin work.bound.first.parameters.numVariables.val,
    ∃ left : Reader work.bound.first.parameters.width ctx.fieldFuel world work.bound.parent work.compression (run program world).run.2 i.val,
    ∃ right : Reader work.bound.first.parameters.width ctx.fieldFuel world work.bound.parent work.compression (run program world).run.2 j.val,
    ∃ first : ProgramFirstStreamRead.First program world (phase right).pending.input,
      i.val < j.val ∧ left.entry.1.state.phase.consumed ∉ ReceiptPayloadView.payloads (runPrefix first.position program world).run.2

theorem covers {A : Type} (program : Program A) (ctx : Context) (world : World) (work : Prepared)
    (facts : Facts program ctx world work) (unnamed : Unnamed program ctx world work) : ProgramReceiptCoverage.Bad program world := by
  obtain ⟨i,j,left,right,first,less,missing⟩ := unnamed
  by_contra safe
  exact missing ((facts i j left right less).2.2.2 first safe)

end
end FormalProof4FHE.HasteBoots.NativeGoldLinearProgramLineage
