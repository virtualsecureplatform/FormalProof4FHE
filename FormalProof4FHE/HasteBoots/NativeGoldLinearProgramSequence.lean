module
public import FormalProof4FHE.HasteBoots.NativeGoldLinearReceiptSequence
public import FormalProof4FHE.HasteBoots.NativeGoldLinearProgramViews
import all Init.Data.String.Defs
@[expose] public section

/-! The exact original native receipt suffix at every linear phase is derived
from the actual program, its literal binding and sampler trace. Parent
receipt counts and source dimensions are not supplied as matching facts. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldLinearProgramSequence
open NativeGoldLinearProgram (Context Prepared)
open NativeGoldLinearReaders (Reader)
open NativeGoldLinearReaderCuts (phase)
open NativeGoldRelationOpenings (Result)
open NativeTranscriptFraming (Framed)
open InputIndexedOracle (World)
open OracleProgram (Program run)
noncomputable section

def Ordered {A : Type} (program : Program A) (ctx : Context) (world : World) (work : Prepared) : Prop :=
  ∀ index : Fin work.bound.first.parameters.numVariables.val,
    ∀ reader : Reader work.bound.first.parameters.width ctx.fieldFuel world work.bound.parent work.compression
      (run program world).run.2 index.val,
      NativeGoldLinearReceiptSequence.Ordered work.bound.parent world work.compression 0 index.val (phase reader).pending.input

theorem within {A Memory : Type} (program : Program A) (ctx : Context) (choose : NativeGoldPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (work : Prepared) (result : Result Memory)
    (computed : (run (NativeGoldLinearProgram.program ctx choose memory) world).run.1 = .verification work result)
    (framed : Framed ctx.parent) (sourceCount : ctx.sources.val.length ≤ 2^21) (relationCount : ctx.relations.val.length ≤ 2^21)
    (terms : ∀ relation ∈ ctx.relations.val, relation.val.length ≤ 1024) : Ordered program ctx world work := by
  have original := NativeGoldLinearProgram.program_origin ctx choose memory world work result computed
  have bound := NativeTranscriptFraming.of_extension framed
    (NativeGoldLinearTranscriptExtension.binding ctx world work.bound original.1 sourceCount relationCount terms)
  obtain ⟨frames,bytes,valid⟩ := bound
  have framedBound : ReceiptSequence.Framed work.bound.parent :=
    ⟨frames,by rw [bytes]; exact TranscriptFrame.decodeAll_encodeMany frames valid⟩
  have trace := NativeGoldLinearSampling.compress_trace work.bound.first.parameters.width ctx.fieldFuel
    work.bound.first.parameters.numVariables.val ⟨work.bound.parent,[]⟩ world
  obtain ⟨suffix,entries,length,_,_,phases⟩ := NativeGoldLinearReceiptSequence.trace trace work.compression original.2.1 framedBound
  simp only [List.nil_append] at entries
  intro index reader
  obtain ⟨entry,atEntry,entryFrames⟩ := phases index
  have actual := reader.atEntry
  rw [entries] at actual
  have same := Option.some.inj (actual.symm.trans atEntry)
  constructor
  · rw [entries,List.drop_zero,length]
    exact Nat.le_of_lt index.isLt
  · change ReceiptFrameView.frames (NativeGoldLinearPhaseTrace.pending reader.entry).input = _
    rw [same,entries,List.drop_zero]
    exact entryFrames

theorem radix {A Memory : Type} (program : Program A) (ctx : NativeGoldRadixProgram.Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (reached : NativeGoldRadixProgram.Reached Memory) (result : NativeGoldLookupVerification.Outcome Memory)
    (computed : (run (NativeGoldRadixProgram.program ctx single batch memory) world).run.1 = .lookup reached result)
    (framed : Framed ctx.parent) :
    Ordered program (NativeGoldRadixProgram.linearContext ctx reached.assembly reached.relations) world reached.linearWork := by
  have original := NativeGoldRadixProgram.program_origin ctx single batch memory world reached result computed
  have bound := NativeGoldRadixBinding.binding_origin ctx.parent ctx.input world reached.bound original.1
  have geometry := NativeGoldRadixBinding.geometry_spec ctx.input reached.bound.geometry bound.1
  have digits := (NativeGoldPbsDigits.count_spec _ _ _ _ geometry.1).choose_spec.2.2
  have assembled := NativeGoldRadixConstruction.assemble_spec ctx.input reached.bound ctx.proof.borrowRoots reached.assembly original.2.1
  have relations := NativeGoldRadixPrefixExtension.relations_size ctx.input.config reached.relations original.2.2.1
  have first := NativeGoldRadixPrefixExtension.binding ctx.parent ctx.input world reached.bound original.1
  have roots := NativeGoldSetupFrameSize.roots_length ctx.proof.borrowRoots
  have borrowCount : ctx.proof.borrowRoots.val.length ≤ 65 := by omega
  have borrow : NativeTranscriptExtension.Extends reached.bound.parent reached.assembly.parent := by
    rw [assembled.2.2.2.2]
    apply NativeTranscriptExtension.absorb _ 1 (NativeTranscript.utf8 "packed canonical decomposition borrow roots") _
    constructor
    · change (NativeTranscript.utf8 "packed canonical decomposition borrow roots").length < TranscriptFrame.lengthLimit
      decide +kernel
    · exact lt_of_le_of_lt (show (NativeGoldPbsSetupWire.rootsCodec.encode ctx.proof.borrowRoots).length ≤ 4169 by omega)
        (by decide +kernel : 4169 < TranscriptFrame.lengthLimit)
  have sourceCount : reached.assembly.linear.val.length ≤ 130 := by
    rw [assembled.2.2.1,List.length_cons,List.length_append,geometry.2.1,assembled.2.1]
    simp only [NativeGoldPbsParameters.publicSources,List.length_map]
    omega
  exact within program (NativeGoldRadixProgram.linearContext ctx reached.assembly reached.relations)
    single memory world reached.linearWork (.done reached.linear) original.2.2.2.1
    (NativeTranscriptFraming.of_extension framed (first.trans borrow))
    (sourceCount.trans (by decide +kernel)) (by change reached.relations.val.length ≤ 2^21; omega)
    (fun relation member => (relations.2 relation member).trans (by decide +kernel))


end
end FormalProof4FHE.HasteBoots.NativeGoldLinearProgramSequence
