module
public import FormalProof4FHE.HasteBoots.NativeGoldLinearProgramReaders
public import FormalProof4FHE.HasteBoots.NativeLookupCommonFirstCut
@[expose] public section

/-! Every original linear source slot retains its actual parameter-context
preimage at each original reader's first cut, outside the existing late-context
event. Context computations and observations come from the original binding;
no parameter object is inferred from a root, digest or compatible geometry. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldLinearContextCuts
open NativeGoldLinearProgram (Context Prepared)
open NativeGoldRelationOpenings (Result)
open NativeCanonicalLookupWire (Source)
open InputIndexedOracle (World)
open OracleProgram (Program run)
noncomputable section

/-- The successful binding emits exactly its original context-collection log. -/
theorem contexts_log (ctx : Context) (world : World) (bound : NativeGoldLinearWire.Bound)
    (computed : (run (NativeGoldLinearWire.binding ctx.parent ctx.sources ctx.relations) world).run.1 = some bound) :
    (run (NativeGoldLinearWire.binding ctx.parent ctx.sources ctx.relations) world).run.2 =
      (run (NativeSharedLookupParent.contexts NativeGoldBlockCode.description.row ctx.sources.val) world).run.2 := by
  have original := NativeGoldLinearWire.binding_origin ctx.parent ctx.sources ctx.relations world bound computed
  simp only [NativeGoldLinearWire.binding,original.1,original.2.1,ite_true,OracleProgram.run_bind,
    ObservationReplay.run_bind,original.2.2.1,dite_eq_left bound.keys.property,run,
    CanonicalTranscriptSampler.run_pure,List.append_nil]

theorem binding_log {Memory : Type} (ctx : Context) (choose : NativeGoldPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) :
    (run (NativeGoldLinearWire.binding ctx.parent ctx.sources ctx.relations) world).run.2.Sublist
      (run (NativeGoldLinearProgram.program ctx choose memory) world).run.2 := by
  simp only [NativeGoldLinearProgram.program,OracleProgram.run_bind,ObservationReplay.run_bind]
  exact List.sublist_append_left _ _

def AtFirst {A : Type} (program : Program A) (ctx : Context) (world : World) (work : Prepared) : Prop :=
  ctx.sources.val.head? = some work.bound.first ∧
  (run (NativeSharedLookupParent.contexts NativeGoldBlockCode.description.row ctx.sources.val) world).run.1 = some work.bound.keys.val ∧
  ∀ index : Fin work.bound.first.parameters.numVariables.val,
    ∃ reader : NativeGoldLinearReaders.Reader work.bound.first.parameters.width ctx.fieldFuel world work.bound.parent
        work.compression (run program world).run.2 index.val,
      NativeGoldLinearReaderCuts.AtFirst program work.bound.keys.val reader ∧
      ∀ first : ProgramFirstStreamRead.First program world (NativeGoldLinearReaderCuts.phase reader).pending.input,
        ∀ slot : Fin ctx.sources.val.length, ∃ key : Source,
          work.bound.keys.val[slot.val]? = some key ∧ key.2 = (ctx.sources.val.get slot).root ∧
          (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row (ctx.sources.val.get slot).parameters) world).run.1 = some key.1 ∧
          NativeLookupCommonFirstCut.AtCut first key (ctx.sources.val.get slot).parameters

theorem upgrade {A Memory : Type} (program : Program A) (ctx : Context) (choose : NativeGoldPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (work : Prepared) (result : Result Memory)
    (computed : (run (NativeGoldLinearProgram.program ctx choose memory) world).run.1 = .verification work result)
    (observed : (run (NativeGoldLinearProgram.program ctx choose memory) world).run.2.Sublist (run program world).run.2)
    (selected : NativeGoldLinearProgramReaders.AtFirst program ctx world work) :
    AtFirst program ctx world work ∨ ProgramContextTarget.Bad program world := by
  by_cases bad : ProgramContextTarget.Bad program world
  · exact Or.inr bad
  left
  have original := NativeGoldLinearProgram.program_origin ctx choose memory world work result computed
  have bound := NativeGoldLinearWire.binding_origin ctx.parent ctx.sources ctx.relations world work.bound original.1
  have contextLog : (run (NativeSharedLookupParent.contexts NativeGoldBlockCode.description.row ctx.sources.val) world).run.2.Sublist
      (run program world).run.2 := by
    rw [←contexts_log ctx world work.bound original.1]
    exact (binding_log ctx choose memory world).trans observed
  refine ⟨bound.1,bound.2.2.1,?_⟩
  intro index
  obtain ⟨reader,cut⟩ := selected index
  refine ⟨reader,cut,?_⟩
  intro first slot
  obtain ⟨key,keyAt,context,root⟩ := NativeRegistryAncestry.contexts_slot NativeGoldBlockCode.description.row ctx.sources.val
    world work.bound.keys.val bound.2.2.1 slot
  have member := List.mem_of_getElem? keyAt
  obtain ⟨chosen,ordered,fresh,owners⟩ := cut
  have entry := ordered.subset (List.mem_map.mpr ⟨key,member,rfl⟩)
  have full := (SelectedSourceContext.contexts_log NativeGoldBlockCode.description.row ctx.sources.val world work.bound.keys.val
    bound.2.2.1 (ctx.sources.val.get slot) (List.get_mem _ _)).trans contextLog
  rcases SelectedSourceContext.cached program world _ key ⟨chosen,entry,owners key member⟩
      (ctx.sources.val.get slot).parameters context full with cached | impossible
  · exact ⟨key,keyAt,root,context,NativeLookupCommonFirstCut.at_cut first key _ cached⟩
  · exact (bad impossible).elim

theorem radix {A Memory : Type} (program : Program A) (ctx : NativeGoldRadixProgram.Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (reached : NativeGoldRadixProgram.Reached Memory) (result : NativeGoldLookupVerification.Outcome Memory)
    (computed : (run (NativeGoldRadixProgram.program ctx single batch memory) world).run.1 = .lookup reached result)
    (observed : (run (NativeGoldRadixProgram.program ctx single batch memory) world).run.2.Sublist (run program world).run.2)
    (selected : NativeGoldLinearProgramReaders.AtFirst program
      (NativeGoldRadixProgram.linearContext ctx reached.assembly reached.relations) world reached.linearWork) :
    AtFirst program (NativeGoldRadixProgram.linearContext ctx reached.assembly reached.relations) world reached.linearWork ∨
      ProgramContextTarget.Bad program world := by
  have original := NativeGoldRadixProgram.program_origin ctx single batch memory world reached result computed
  exact upgrade program (NativeGoldRadixProgram.linearContext ctx reached.assembly reached.relations) single memory world
    reached.linearWork (.done reached.linear) original.2.2.2.1
    ((NativeGoldLinearReceipts.radix_log ctx single batch memory world reached result computed).trans observed) selected

end
end FormalProof4FHE.HasteBoots.NativeGoldLinearContextCuts
