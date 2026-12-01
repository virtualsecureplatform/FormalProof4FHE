module
public import FormalProof4FHE.HasteBoots.NativeGoldLinearContextCuts
public import FormalProof4FHE.HasteBoots.OriginalGoldLinearCompression
@[expose] public section

/-! Original allocated linear source objects and decoder tables at the actual
ordered reader cuts. The full original PP and every raw source slot survive;
only the already selected owner log supplies the analysis decoder. Equality
here is within one world. Cross-world family fixation remains separate. -/
namespace FormalProof4FHE.HasteBoots.OriginalGoldLinearContextCuts
open ClassicalGoldRoleBundle (Bundle Stage parameters)
open NativeGoldLinearProgram (Context Prepared)
open NativeCanonicalLookupWire (Source)
open ConstructedGoldClassicalLookupSourceRoles (Uniform)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open InputIndexedOracle (World)
open OracleProgram (Program run runPrefix)
noncomputable section

def source (bundle : Bundle) (stage : Stage) (ctx : Context) (world : World) (dummy : Digest)
    (history : List Observation) (slot : Fin ctx.sources.val.length) :=
  ConstructedGoldNativeSource.logical bundle stage dummy
    (InputIndexedOracle.sha512 world (GoldContextInput.bytes (parameters bundle stage)))
    (ctx.sources.val.get slot).root history (parameters bundle stage).numVariables.val

theorem source_at_cut {A : Type} (program : Program A) (bundle : Bundle) (stage : Stage) (ctx : Context) (world : World)
    {input : InputIndexedOracle.Input} (first : ProgramFirstStreamRead.First program world input)
    (slot : Fin ctx.sources.val.length) (key : Source) (root : key.2 = (ctx.sources.val.get slot).root)
    (computed : (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row (parameters bundle stage)) world).run.1 = some key.1)
    (selected : NativeLookupCommonFirstCut.AtCut first key (parameters bundle stage)) (dummy : Digest) :
    source bundle stage ctx world dummy (run program world).run.2 slot =
      source bundle stage ctx world dummy (runPrefix first.position program world).run.2 slot := by
  rw [GoldContextCollision.context_run] at computed
  have digest : key.1 = InputIndexedOracle.sha512 world (GoldContextInput.bytes (parameters bundle stage)) :=
    (Option.some.inj computed).symm
  unfold source
  rw [←digest,←root]
  unfold ConstructedGoldNativeSource.logical
  rw [selected.2.1]

def AtFirst {A : Type} (program : Program A) (bundle : Bundle) (stage : Stage)
    (ctx : Context) (world : World) (work : Prepared) : Prop :=
  Uniform ctx.sources (parameters bundle stage) ∧ work.bound.first.parameters = parameters bundle stage ∧
  ∀ index : Fin work.bound.first.parameters.numVariables.val,
    ∃ reader : NativeGoldLinearReaders.Reader work.bound.first.parameters.width ctx.fieldFuel world work.bound.parent
        work.compression (run program world).run.2 index.val,
      NativeGoldLinearReaderCuts.AtFirst program work.bound.keys.val reader ∧
      ∀ first : ProgramFirstStreamRead.First program world (NativeGoldLinearReaderCuts.phase reader).pending.input,
        ∀ slot : Fin ctx.sources.val.length, ∃ key : Source,
          work.bound.keys.val[slot.val]? = some key ∧ key.2 = (ctx.sources.val.get slot).root ∧
          (ctx.sources.val.get slot).parameters = parameters bundle stage ∧
          (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row (parameters bundle stage)) world).run.1 = some key.1 ∧
          NativeLookupCommonFirstCut.AtCut first key (parameters bundle stage) ∧
          ∀ dummy, source bundle stage ctx world dummy (run program world).run.2 slot =
            source bundle stage ctx world dummy (runPrefix first.position program world).run.2 slot

theorem upgrade {A : Type} (program : Program A) (bundle : Bundle) (stage : Stage) (ctx : Context) (world : World) (work : Prepared)
    (cuts : NativeGoldLinearContextCuts.AtFirst program ctx world work)
    (roles : Uniform ctx.sources (parameters bundle stage)) : AtFirst program bundle stage ctx world work := by
  refine ⟨roles,roles work.bound.first (List.mem_of_head? cuts.1),?_⟩
  intro index
  obtain ⟨reader,selected,slots⟩ := cuts.2.2 index
  refine ⟨reader,selected,?_⟩
  intro first slot
  obtain ⟨key,keyAt,root,computed,chosen⟩ := slots first slot
  have same := roles (ctx.sources.val.get slot) (List.get_mem _ _)
  rw [same] at computed chosen
  exact ⟨key,keyAt,root,same,computed,chosen,fun dummy =>
    source_at_cut program bundle stage ctx world first slot key root computed chosen dummy⟩

theorem tables_eq_source {Memory : Type} (bundle : Bundle) (stage : Stage) (ctx : NativeGoldRadixProgram.Context)
    (world : World) (reached : NativeGoldRadixProgram.Reached Memory) (layout : NativeGoldRadixLayout.Spec ctx reached)
    (dummy : Digest) (history : List Observation) (factor : Fin (2*reached.bound.geometry.digits.val+2)) :
    OriginalGoldLinearCompression.tables bundle stage ctx world reached layout dummy history factor =
      source bundle stage (NativeGoldRadixProgram.linearContext ctx reached.assembly reached.relations) world dummy history
        (Fin.cast layout.linearCount.symm factor) := rfl

theorem tables_at_cut {A Memory : Type} (program : Program A) (bundle : Bundle) (stage : Stage)
    (ctx : NativeGoldRadixProgram.Context) (world : World) (reached : NativeGoldRadixProgram.Reached Memory)
    (layout : NativeGoldRadixLayout.Spec ctx reached)
    (cuts : AtFirst program bundle stage (NativeGoldRadixProgram.linearContext ctx reached.assembly reached.relations) world reached.linearWork)
    (index : Fin reached.linearWork.bound.first.parameters.numVariables.val) :
    ∃ reader : NativeGoldLinearReaders.Reader reached.linearWork.bound.first.parameters.width ctx.runtime.fieldFuel world
        reached.linearWork.bound.parent reached.linearWork.compression (run program world).run.2 index.val,
      NativeGoldLinearReaderCuts.AtFirst program reached.linearWork.bound.keys.val reader ∧
      ∀ first : ProgramFirstStreamRead.First program world (NativeGoldLinearReaderCuts.phase reader).pending.input,
        ∀ dummy, OriginalGoldLinearCompression.tables bundle stage ctx world reached layout dummy (run program world).run.2 =
          OriginalGoldLinearCompression.tables bundle stage ctx world reached layout dummy (runPrefix first.position program world).run.2 := by
  obtain ⟨reader,selected,slots⟩ := cuts.2.2 index
  refine ⟨reader,selected,?_⟩
  intro first dummy
  funext factor
  rw [tables_eq_source,tables_eq_source]
  obtain ⟨key,keyAt,root,same,computed,chosen,fixed⟩ := slots first (Fin.cast layout.linearCount.symm factor)
  exact fixed dummy

end
end FormalProof4FHE.HasteBoots.OriginalGoldLinearContextCuts
