module
public import FormalProof4FHE.HasteBoots.ProgramReceiptCoverage
@[expose] public section

/-! Every actual receipt quoted by a positively queried framed input has its
raw payload named by that first read, or hits the existing full-program
fresh-receipt ledger. This also covers prequeries of future native phases. -/
namespace FormalProof4FHE.HasteBoots.QuotedReceiptFirstRead
open InputIndexedOracle (Input World)
open NativeTranscript (Observation FieldPhase)
open OracleProgram (Program run runPrefix)
open ProgramFirstStreamRead (First)
noncomputable section

theorem input_apart (input : Input) (world : World) (phase : FieldPhase)
    (quoted : ReceiptFrameView.frame world phase ∈ ReceiptFrameView.frames input) :
    input ≠ NativeReceiptPrefixView.key phase.consumed := by
  intro same
  rw [same] at quoted
  simp only [ReceiptFrameView.frames,
    show NativeReceiptPrefixView.key phase.consumed = NativeTranscript.utf8 "HasteBoots consumed field bytes v1" ++ phase.consumed from rfl,
    NativeTranscript.receipt_decode_rejected,Option.getD_none,List.filter_nil,List.not_mem_nil] at quoted

theorem named_or_event {A : Type} (program : Program A) (world : World) (input : Input) (phase : FieldPhase)
    (outer : First program world input)
    (quoted : ReceiptFrameView.frame world phase ∈ ReceiptFrameView.frames input)
    (receipt : Observation.output (NativeReceiptPrefixView.key phase.consumed) 0
      (InputIndexedOracle.bytes world (NativeReceiptPrefixView.key phase.consumed) 0 64) ∈ (run program world).run.2) :
    phase.consumed ∈ ReceiptPayloadView.payloads (runPrefix outer.position program world).run.2 ∨
      ∃ first : First program world (NativeReceiptPrefixView.key phase.consumed), outer.position < first.position ∧
        FreshReceiptTargetRisk.event OracleProgramMachine.step (runPrefix first.position program world).run world := by
  by_cases named : phase.consumed ∈ ReceiptPayloadView.payloads (runPrefix outer.position program world).run.2
  · exact Or.inl named
  · apply Or.inr
    have unseen : CausalStreamExposure.seen (runPrefix outer.position program world).run.2
        (NativeReceiptPrefixView.key phase.consumed) = false := by
      cases seen : CausalStreamExposure.seen (runPrefix outer.position program world).run.2
          (NativeReceiptPrefixView.key phase.consumed) with
      | false => rfl
      | true => exact False.elim (named (ReceiptPayloadView.seen _ _ seen))
    obtain ⟨first⟩ := ProgramFirstStreamRead.of_output program world _ 0 _
      (by intro empty; have length := congrArg List.length empty; simp only [InputIndexedOracle.bytes_length,List.length_nil] at length; contradiction) receipt
    have ordered := ReceiptFirstReadCoverage.before_of_unseen outer first (input_apart input world phase quoted) unseen
    refine ⟨first,ordered,?_⟩
    have selected : FreshReceiptTargetRisk.select OracleProgramMachine.step (runPrefix first.position program world).run =
        some phase.consumed := by
      simp only [FreshReceiptTargetRisk.select,first.selected,Option.bind_some,ReceiptPayloadView.read_key]
    simp only [FreshReceiptTargetRisk.event,selected]
    exact ReceiptDigestTargets.observed input _ outer.offset world phase _
      (by intro empty; have length := congrArg List.length empty; simp only [InputIndexedOracle.bytes_length,List.length_nil] at length; have positive := outer.positive; omega)
      (ReceiptFirstReadCoverage.output_before outer first ordered) quoted

theorem named {A : Type} (program : Program A) (world : World) (input : Input) (phase : FieldPhase)
    (outer : First program world input)
    (quoted : ReceiptFrameView.frame world phase ∈ ReceiptFrameView.frames input)
    (receipt : Observation.output (NativeReceiptPrefixView.key phase.consumed) 0
      (InputIndexedOracle.bytes world (NativeReceiptPrefixView.key phase.consumed) 0 64) ∈ (run program world).run.2)
    (safe : ¬ ProgramReceiptCoverage.Bad program world) :
    phase.consumed ∈ ReceiptPayloadView.payloads (runPrefix outer.position program world).run.2 := by
  rcases named_or_event program world input phase outer quoted receipt with known | ⟨first,_,hit⟩
  · exact known
  · exact False.elim (safe ⟨first.position,hit⟩)

end
end FormalProof4FHE.HasteBoots.QuotedReceiptFirstRead
