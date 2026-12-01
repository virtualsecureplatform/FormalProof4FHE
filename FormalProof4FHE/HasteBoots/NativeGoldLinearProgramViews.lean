module
public import FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseTrace
public import FormalProof4FHE.HasteBoots.NativeGoldLinearProgramReaders
import all Init.Data.String.Defs
@[expose] public section

/-! Every actual original linear reader's complete pending input identifies
its literal current binding, raw relation/source vectors and native ordinal.
The view follows the actual sampler trace, not arbitrary parent extension. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldLinearProgramViews
open NativeGoldLinearProgram (Context Prepared)
open NativeGoldRelationOpenings (Result)
open NativeTranscriptFraming (Framed)
open InputIndexedOracle (World)
open OracleProgram (Program run)
noncomputable section

def Views {A : Type} (program : Program A) (ctx : Context) (world : World) (work : Prepared) : Prop :=
  work.bound.keys.val.length = ctx.sources.val.length ∧
  ∀ index : Fin work.bound.first.parameters.numVariables.val,
    ∀ reader : NativeGoldLinearReaders.Reader work.bound.first.parameters.width ctx.fieldFuel world work.bound.parent
        work.compression (run program world).run.2 index.val,
      NativeGoldLinearFrameView.fromInput (NativeGoldLinearReaderCuts.phase reader).pending.input =
        some (NativeGoldLinearFrameView.binding work.bound.keys ctx.relations,index.val+1)

private theorem frame_fits (ctx : Context) (world : World) (bound : NativeGoldLinearWire.Bound)
    (computed : (run (NativeGoldLinearWire.binding ctx.parent ctx.sources ctx.relations) world).run.1 = some bound)
    (sources : ctx.sources.val.length ≤ 2^21) (relations : ctx.relations.val.length ≤ 2^21)
    (terms : ∀ relation ∈ ctx.relations.val, relation.val.length ≤ 1024) :
    TranscriptFrame.Valid (NativeGoldLinearFrameView.binding bound.keys ctx.relations) := by
  have original := NativeGoldLinearWire.binding_origin ctx.parent ctx.sources ctx.relations world bound computed
  have count := NativeSharedLookupParent.contexts_length NativeGoldBlockCode.description.row ctx.sources.val world bound.keys.val original.2.2.1
  have size := NativeGoldLinearFrameSize.payload_length bound.keys ctx.relations 1024 terms
  have keys : bound.keys.val.length ≤ 2^21 := by rw [count]; exact sources
  have keySize := Nat.mul_le_mul_left 128 keys
  have relationSize := Nat.mul_le_mul_left (9+18*1024) relations
  constructor
  · change NativeGoldLinearMessage.label.length < TranscriptFrame.lengthLimit
    decide +kernel
  · exact lt_of_le_of_lt (show (NativeGoldLinearWire.payload bound.keys ctx.relations).length ≤ 18+(128+9+18*1024)*2^21 by omega)
      (by decide +kernel : 18+(128+9+18*1024)*2^21 < TranscriptFrame.lengthLimit)

theorem within {A Memory : Type} (program : Program A) (ctx : Context) (choose : NativeGoldPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (work : Prepared) (result : Result Memory)
    (computed : (run (NativeGoldLinearProgram.program ctx choose memory) world).run.1 = .verification work result)
    (framed : Framed ctx.parent) (sourceCount : ctx.sources.val.length ≤ 2^21) (relationCount : ctx.relations.val.length ≤ 2^21)
    (terms : ∀ relation ∈ ctx.relations.val, relation.val.length ≤ 1024) : Views program ctx world work := by
  have original := NativeGoldLinearProgram.program_origin ctx choose memory world work result computed
  have bound := NativeGoldLinearWire.binding_origin ctx.parent ctx.sources ctx.relations world work.bound original.1
  have fits := frame_fits ctx world work.bound original.1 sourceCount relationCount terms
  have located : NativeGoldLinearPhaseTrace.Located work.bound.parent (NativeGoldLinearFrameView.binding work.bound.keys ctx.relations) 0 := by
    rw [bound.2.2.2]
    exact NativeGoldLinearPhaseTrace.bound ctx.parent work.bound.keys ctx.relations framed fits
  have trace := NativeGoldLinearSampling.compress_trace work.bound.first.parameters.width ctx.fieldFuel
    work.bound.first.parameters.numVariables.val ⟨work.bound.parent,[]⟩ world
  refine ⟨NativeSharedLookupParent.contexts_length NativeGoldBlockCode.description.row ctx.sources.val world work.bound.keys.val bound.2.2.1,?_⟩
  intro index reader
  obtain ⟨entry,atEntry,entryLocated⟩ := NativeGoldLinearPhaseTrace.phases trace work.compression original.2.1 _ 0 located index
  simp only [List.length_nil,Nat.zero_add] at atEntry entryLocated
  have same := Option.some.inj (reader.atEntry.symm.trans atEntry)
  change NativeGoldLinearFrameView.fromInput (NativeGoldLinearPhaseTrace.pending reader.entry).input = _
  rw [same]
  exact NativeGoldLinearPhaseTrace.fromInput entryLocated

theorem radix {A Memory : Type} (program : Program A) (ctx : NativeGoldRadixProgram.Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (reached : NativeGoldRadixProgram.Reached Memory) (result : NativeGoldLookupVerification.Outcome Memory)
    (computed : (run (NativeGoldRadixProgram.program ctx single batch memory) world).run.1 = .lookup reached result)
    (framed : Framed ctx.parent) :
    Views program (NativeGoldRadixProgram.linearContext ctx reached.assembly reached.relations) world reached.linearWork := by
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
end FormalProof4FHE.HasteBoots.NativeGoldLinearProgramViews
