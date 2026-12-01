module
public import FormalProof4FHE.HasteBoots.NativeGoldLinearReaderCuts
public import FormalProof4FHE.HasteBoots.NativeGoldLinearReceipts
public import FormalProof4FHE.HasteBoots.NativeGoldRadixPrefixExtension
import all Init.Data.String.Defs
@[expose] public section

/-! Original native linear verification recovers every ordered reader and
first-read source owner from the actual containing run. Radix constructors
supply the linear-frame domain; there are no supplied reader, source log,
query, first-read, positivity or accepted-opening certificates. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldLinearProgramReaders
open NativeGoldLinearProgram (Context Prepared)
open NativeGoldRelationOpenings (Result)
open NativeTranscript (utf8)
open NativeTranscriptFraming (Framed)
open InputIndexedOracle (World)
open OracleProgram (Program run)
noncomputable section

def AtFirst {A : Type} (program : Program A) (ctx : Context) (world : World) (work : Prepared) : Prop :=
  ∀ index : Fin work.bound.first.parameters.numVariables.val,
    ∃ reader : NativeGoldLinearReaders.Reader work.bound.first.parameters.width ctx.fieldFuel world work.bound.parent
        work.compression (run program world).run.2 index.val,
      NativeGoldLinearReaderCuts.AtFirst program work.bound.keys.val reader

theorem query_log {Memory : Type} (ctx : Context) (choose : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory)
    (world : World) (work : Prepared) (result : Result Memory)
    (computed : (run (NativeGoldLinearProgram.program ctx choose memory) world).run.1 = .verification work result) :
    (run (NativeGoldLinearProgram.queryProgram ctx work.bound) world).run.2.Sublist
      (run (NativeGoldLinearProgram.program ctx choose memory) world).run.2 := by
  have original := NativeGoldLinearProgram.program_origin ctx choose memory world work result computed
  simp only [NativeGoldLinearProgram.program,OracleProgram.run_bind,ObservationReplay.run_bind,original.1]
  exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)

theorem readers {A Memory : Type} (program : Program A) (ctx : Context) (choose : NativeGoldPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (work : Prepared) (result : Result Memory)
    (computed : (run (NativeGoldLinearProgram.program ctx choose memory) world).run.1 = .verification work result)
    (observed : (run (NativeGoldLinearProgram.program ctx choose memory) world).run.2.Sublist (run program world).run.2)
    (index : Fin work.bound.first.parameters.numVariables.val) :
    Nonempty (NativeGoldLinearReaders.Reader work.bound.first.parameters.width ctx.fieldFuel world work.bound.parent
      work.compression (run program world).run.2 index.val) := by
  have original := NativeGoldLinearProgram.program_origin ctx choose memory world work result computed
  obtain ⟨reader⟩ := NativeGoldLinearReaders.compress work.bound.first.parameters.width ctx.fieldFuel
    work.bound.first.parameters.numVariables.val ⟨work.bound.parent,[]⟩ world work.compression original.2.1 index
  simpa only [List.length_nil,Nat.zero_add] using
    reader.mono ((query_log ctx choose memory world work result computed).trans observed)

private theorem frame_fits (ctx : Context) (world : World) (bound : NativeGoldLinearWire.Bound)
    (computed : (run (NativeGoldLinearWire.binding ctx.parent ctx.sources ctx.relations) world).run.1 = some bound)
    (sources : ctx.sources.val.length ≤ 2^21) (relations : ctx.relations.val.length ≤ 2^21)
    (terms : ∀ relation ∈ ctx.relations.val, relation.val.length ≤ 1024) :
    TranscriptFrame.Valid ⟨1,NativeGoldLinearMessage.label,NativeGoldLinearWire.payload bound.keys ctx.relations⟩ := by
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
    (observed : (run (NativeGoldLinearProgram.program ctx choose memory) world).run.2.Sublist (run program world).run.2)
    (framed : Framed ctx.parent) (sourceCount : ctx.sources.val.length ≤ 2^21) (relationCount : ctx.relations.val.length ≤ 2^21)
    (terms : ∀ relation ∈ ctx.relations.val, relation.val.length ≤ 1024) : AtFirst program ctx world work := by
  have original := NativeGoldLinearProgram.program_origin ctx choose memory world work result computed
  have bound := NativeGoldLinearWire.binding_origin ctx.parent ctx.sources ctx.relations world work.bound original.1
  have fits := frame_fits ctx world work.bound original.1 sourceCount relationCount terms
  intro index
  obtain ⟨reader⟩ := readers program ctx choose memory world work result computed observed index
  refine ⟨reader,?_⟩
  have incoming : NativeTranscriptExtension.Extends
      (NativeGoldLinearWire.append ctx.parent work.bound.keys ctx.relations) work.bound.parent := by
    rw [bound.2.2.2]
    exact NativeTranscriptExtension.Extends.refl _
  exact NativeGoldLinearReaderCuts.at_first (fun _ => 0) program ctx.parent work.bound.keys ctx.relations reader
    framed fits incoming (List.Sublist.refl _)

theorem radix {A Memory : Type} (program : Program A) (ctx : NativeGoldRadixProgram.Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (reached : NativeGoldRadixProgram.Reached Memory) (result : NativeGoldLookupVerification.Outcome Memory)
    (computed : (run (NativeGoldRadixProgram.program ctx single batch memory) world).run.1 = .lookup reached result)
    (observed : (run (NativeGoldRadixProgram.program ctx single batch memory) world).run.2.Sublist (run program world).run.2)
    (framed : Framed ctx.parent) :
    AtFirst program (NativeGoldRadixProgram.linearContext ctx reached.assembly reached.relations) world reached.linearWork := by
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
    apply NativeTranscriptExtension.absorb _ 1 (utf8 "packed canonical decomposition borrow roots") _
    constructor
    · change (utf8 "packed canonical decomposition borrow roots").length < TranscriptFrame.lengthLimit
      decide +kernel
    · exact lt_of_le_of_lt (show (NativeGoldPbsSetupWire.rootsCodec.encode ctx.proof.borrowRoots).length ≤ 4169 by omega)
        (by decide +kernel : 4169 < TranscriptFrame.lengthLimit)
  have sourceCount : reached.assembly.linear.val.length ≤ 130 := by
    rw [assembled.2.2.1,List.length_cons,List.length_append,geometry.2.1,assembled.2.1]
    simp only [NativeGoldPbsParameters.publicSources,List.length_map]
    omega
  exact within program (NativeGoldRadixProgram.linearContext ctx reached.assembly reached.relations)
    single memory world reached.linearWork (.done reached.linear) original.2.2.2.1
    ((NativeGoldLinearReceipts.radix_log ctx single batch memory world reached result computed).trans observed)
    (NativeTranscriptFraming.of_extension framed (first.trans borrow))
    (sourceCount.trans (by decide +kernel)) (by change reached.relations.val.length ≤ 2^21; omega)
    (fun relation member => (relations.2 relation member).trans (by decide +kernel))

end
end FormalProof4FHE.HasteBoots.NativeGoldLinearProgramReaders
