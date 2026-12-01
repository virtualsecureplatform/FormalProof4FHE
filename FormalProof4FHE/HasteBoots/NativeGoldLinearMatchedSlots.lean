module
public import FormalProof4FHE.HasteBoots.NativeGoldLinearProgramViews
public import FormalProof4FHE.HasteBoots.NativeGoldLinearContextCuts
public import FormalProof4FHE.HasteBoots.OriginalGoldLinearContextFiber
@[expose] public section

/-! Equal actual native pending bytes identify the current complete linear
source/relation vectors and native ordinal. Corresponding original slots
then retain their root, context and cached PP at the transported first cut;
full PP equality uses the existing hash event, not root compatibility. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldLinearMatchedSlots
open NativeGoldLinearProgram (Context Prepared)
open NativeGoldLinearReaders (Reader)
open NativeGoldLinearReaderCuts (phase)
open NativeCanonicalLookupWire (Source)
open InputIndexedOracle (World)
open OracleProgram (Program run runPrefix)
noncomputable section

theorem binding {A B : Type} (program : Program A) (otherProgram : Program B) (ctx otherContext : Context)
    (world other : World) (work otherWork : Prepared)
    (left : NativeGoldLinearProgramViews.Views program ctx world work)
    (right : NativeGoldLinearProgramViews.Views otherProgram otherContext other otherWork)
    (index : Fin work.bound.first.parameters.numVariables.val) (otherIndex : Fin otherWork.bound.first.parameters.numVariables.val)
    (reader : Reader work.bound.first.parameters.width ctx.fieldFuel world work.bound.parent work.compression (run program world).run.2 index.val)
    (otherReader : Reader otherWork.bound.first.parameters.width otherContext.fieldFuel other otherWork.bound.parent otherWork.compression
      (run otherProgram other).run.2 otherIndex.val)
    (same : (phase reader).pending.input = (phase otherReader).pending.input) :
    work.bound.keys = otherWork.bound.keys ∧ ctx.relations = otherContext.relations ∧ index.val = otherIndex.val ∧
      ctx.sources.val.length = otherContext.sources.val.length := by
  have first := left.2 index reader
  have second := right.2 otherIndex otherReader
  rw [←same] at second
  obtain ⟨keys,relations,ordinal⟩ := NativeGoldLinearFrameView.unique _ _ _ _ _ _ _ first second
  have count := congrArg (fun keys : NativePrefixCodec.Vector Source => keys.val.length) keys
  rw [left.1,right.1] at count
  exact ⟨keys,relations,ordinal,count⟩

private theorem input_unique {width : NativeUsizeMessage.Usize} {fuel : ℕ} {world : World}
    {base : NativeTranscript.Transcript} {after : NativeGoldNttRelationSampling.Compression}
    {log : List NativeTranscript.Observation} {ordinal : ℕ}
    (left right : Reader width fuel world base after log ordinal) : (phase left).pending.input = (phase right).pending.input := by
  have same := Option.some.inj (left.atEntry.symm.trans right.atEntry)
  change (NativeGoldLinearPhaseTrace.pending left.entry).input = (NativeGoldLinearPhaseTrace.pending right.entry).input
  exact congrArg (fun entry => (NativeGoldLinearPhaseTrace.pending entry).input) same

theorem cut {A : Type} (program : Program A) (ctx : Context) (world : World) (work : Prepared)
    (cuts : NativeGoldLinearContextCuts.AtFirst program ctx world work)
    (index : Fin work.bound.first.parameters.numVariables.val)
    (reader : Reader work.bound.first.parameters.width ctx.fieldFuel world work.bound.parent work.compression (run program world).run.2 index.val)
    (first : ProgramFirstStreamRead.First program world (phase reader).pending.input) (slot : Fin ctx.sources.val.length) :
    ∃ key, work.bound.keys.val[slot.val]? = some key ∧ key.2 = (ctx.sources.val.get slot).root ∧
      (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row (ctx.sources.val.get slot).parameters) world).run.1 = some key.1 ∧
      NativeLookupCommonFirstCut.AtCut first key (ctx.sources.val.get slot).parameters := by
  obtain ⟨chosen,selected,slots⟩ := cuts.2.2 index
  have same := input_unique chosen reader
  have actualFirst : ProgramFirstStreamRead.First program world (phase chosen).pending.input := by rw [same]; exact first
  obtain ⟨key,keyAt,root,computed,atCut⟩ := slots actualFirst slot
  have cached : NativeLookupContextAtFirst.CachedAtFirst program world (phase chosen).pending.input key (ctx.sources.val.get slot).parameters :=
    ⟨actualFirst,atCut.1,atCut.2.1,atCut.2.2⟩
  rw [same] at cached
  exact ⟨key,keyAt,root,computed,NativeLookupCommonFirstCut.at_cut first key _ cached⟩

theorem slot {A B : Type} (program : Program A) (otherProgram : Program B) (ctx otherContext : Context)
    (world other : World) (work otherWork : Prepared)
    (left : NativeGoldLinearProgramViews.Views program ctx world work)
    (right : NativeGoldLinearProgramViews.Views otherProgram otherContext other otherWork)
    (leftCuts : NativeGoldLinearContextCuts.AtFirst program ctx world work)
    (rightCuts : NativeGoldLinearContextCuts.AtFirst otherProgram otherContext other otherWork)
    (index : Fin work.bound.first.parameters.numVariables.val) (otherIndex : Fin otherWork.bound.first.parameters.numVariables.val)
    (reader : Reader work.bound.first.parameters.width ctx.fieldFuel world work.bound.parent work.compression (run program world).run.2 index.val)
    (otherReader : Reader otherWork.bound.first.parameters.width otherContext.fieldFuel other otherWork.bound.parent otherWork.compression
      (run otherProgram other).run.2 otherIndex.val)
    (same : (phase reader).pending.input = (phase otherReader).pending.input)
    (first : ProgramFirstStreamRead.First program world (phase reader).pending.input)
    (otherFirst : ProgramFirstStreamRead.First otherProgram other (phase otherReader).pending.input)
    (source : Fin ctx.sources.val.length) (otherSource : Fin otherContext.sources.val.length) (ordinal : source.val = otherSource.val) :
    ∃ key, work.bound.keys.val[source.val]? = some key ∧ otherWork.bound.keys.val[otherSource.val]? = some key ∧
      key.2 = (ctx.sources.val.get source).root ∧ key.2 = (otherContext.sources.val.get otherSource).root ∧
      (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row (ctx.sources.val.get source).parameters) world).run.1 = some key.1 ∧
      (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row (otherContext.sources.val.get otherSource).parameters) other).run.1 = some key.1 ∧
      NativeLookupCommonFirstCut.AtCut first key (ctx.sources.val.get source).parameters ∧
      NativeLookupCommonFirstCut.AtCut otherFirst key (otherContext.sources.val.get otherSource).parameters := by
  have keys := (binding program otherProgram ctx otherContext world other work otherWork left right index otherIndex reader otherReader same).1
  obtain ⟨key,keyAt,root,computed,atCut⟩ := cut program ctx world work leftCuts index reader first source
  obtain ⟨otherKey,otherAt,otherRoot,otherComputed,otherCut⟩ := cut otherProgram otherContext other otherWork rightCuts otherIndex otherReader otherFirst otherSource
  have compared : work.bound.keys.val[source.val]? = some otherKey := by rw [keys,ordinal]; exact otherAt
  have sameKey := Option.some.inj (keyAt.symm.trans compared)
  subst otherKey
  exact ⟨key,keyAt,otherAt,root,otherRoot,computed,otherComputed,atCut,otherCut⟩

theorem parameters_on_fiber {A : Type} (program : Program A) (ctx otherContext : Context)
    (world other : World) (work otherWork : Prepared)
    (left : NativeGoldLinearProgramViews.Views program ctx world work)
    (right : NativeGoldLinearProgramViews.Views program otherContext other otherWork)
    (leftCuts : NativeGoldLinearContextCuts.AtFirst program ctx world work)
    (rightCuts : NativeGoldLinearContextCuts.AtFirst program otherContext other otherWork)
    (index : Fin work.bound.first.parameters.numVariables.val) (otherIndex : Fin otherWork.bound.first.parameters.numVariables.val)
    (reader : Reader work.bound.first.parameters.width ctx.fieldFuel world work.bound.parent work.compression (run program world).run.2 index.val)
    (otherReader : Reader otherWork.bound.first.parameters.width otherContext.fieldFuel other otherWork.bound.parent otherWork.compression
      (run program other).run.2 otherIndex.val)
    (same : (phase reader).pending.input = (phase otherReader).pending.input)
    (first : ProgramFirstStreamRead.First program world (phase reader).pending.input)
    (fiber : (runPrefix first.position program other).run = (runPrefix first.position program world).run)
    (source : Fin ctx.sources.val.length) (otherSource : Fin otherContext.sources.val.length) (ordinal : source.val = otherSource.val)
    (dummy : NativeRootMessage.Digest) :
    ((ctx.sources.val.get source).parameters = (otherContext.sources.val.get otherSource).parameters ∧
      (ctx.sources.val.get source).root = (otherContext.sources.val.get otherSource).root) ∨
      NativeRootFamilyLifetime.Bad dummy (run program world).run.2 := by
  have otherFirst : ProgramFirstStreamRead.First program other (phase otherReader).pending.input := by
    rw [←same]
    exact ProgramFirstReadFiber.transport first other fiber
  obtain ⟨key,keyAt,otherAt,root,otherRoot,computed,otherComputed,atCut,otherCut⟩ :=
    slot program program ctx otherContext world other work otherWork left right leftCuts rightCuts index otherIndex reader otherReader same
      first otherFirst source otherSource ordinal
  have cached : NativeLookupContextAtFirst.CachedAtFirst program other (phase otherReader).pending.input key
      (otherContext.sources.val.get otherSource).parameters := ⟨otherFirst,otherCut.1,otherCut.2.1,otherCut.2.2⟩
  rw [←same] at cached
  have atTransport := NativeLookupCommonFirstCut.at_cut (ProgramFirstReadFiber.transport first other fiber) key _ cached
  rcases OriginalGoldLinearContextFiber.parameters_eq_or_bad first other fiber key _ _ atCut atTransport dummy with equal | bad
  · exact Or.inl ⟨equal,root.symm.trans otherRoot⟩
  · exact Or.inr bad

theorem first_parameters_on_fiber {A : Type} (program : Program A) (ctx otherContext : Context)
    (world other : World) (work otherWork : Prepared)
    (left : NativeGoldLinearProgramViews.Views program ctx world work)
    (right : NativeGoldLinearProgramViews.Views program otherContext other otherWork)
    (leftCuts : NativeGoldLinearContextCuts.AtFirst program ctx world work)
    (rightCuts : NativeGoldLinearContextCuts.AtFirst program otherContext other otherWork)
    (index : Fin work.bound.first.parameters.numVariables.val) (otherIndex : Fin otherWork.bound.first.parameters.numVariables.val)
    (reader : Reader work.bound.first.parameters.width ctx.fieldFuel world work.bound.parent work.compression (run program world).run.2 index.val)
    (otherReader : Reader otherWork.bound.first.parameters.width otherContext.fieldFuel other otherWork.bound.parent otherWork.compression
      (run program other).run.2 otherIndex.val)
    (same : (phase reader).pending.input = (phase otherReader).pending.input)
    (first : ProgramFirstStreamRead.First program world (phase reader).pending.input)
    (fiber : (runPrefix first.position program other).run = (runPrefix first.position program world).run)
    (dummy : NativeRootMessage.Digest) :
    (work.bound.first.parameters = otherWork.bound.first.parameters ∧ work.bound.first.root = otherWork.bound.first.root) ∨
      NativeRootFamilyLifetime.Bad dummy (run program world).run.2 := by
  have leftHead : ctx.sources.val[0]? = some work.bound.first := by simpa only [List.head?_eq_getElem?] using leftCuts.1
  have rightHead : otherContext.sources.val[0]? = some otherWork.bound.first := by simpa only [List.head?_eq_getElem?] using rightCuts.1
  obtain ⟨leftBound,leftSame⟩ := List.getElem?_eq_some_iff.mp leftHead
  obtain ⟨rightBound,rightSame⟩ := List.getElem?_eq_some_iff.mp rightHead
  let source : Fin ctx.sources.val.length := ⟨0,leftBound⟩
  let otherSource : Fin otherContext.sources.val.length := ⟨0,rightBound⟩
  have leftSource : ctx.sources.val.get source = work.bound.first := leftSame
  have rightSource : otherContext.sources.val.get otherSource = otherWork.bound.first := rightSame
  simpa only [leftSource,rightSource] using parameters_on_fiber program ctx otherContext world other work otherWork
    left right leftCuts rightCuts index otherIndex reader otherReader same first fiber source otherSource rfl dummy

theorem original_cut {A : Type} (program : Program A) (bundle : ClassicalGoldRoleBundle.Bundle) (stage : ClassicalGoldRoleBundle.Stage)
    (ctx : Context) (world : World) (work : Prepared)
    (cuts : OriginalGoldLinearContextCuts.AtFirst program bundle stage ctx world work)
    (index : Fin work.bound.first.parameters.numVariables.val)
    (reader : Reader work.bound.first.parameters.width ctx.fieldFuel world work.bound.parent work.compression (run program world).run.2 index.val)
    (first : ProgramFirstStreamRead.First program world (phase reader).pending.input) (source : Fin ctx.sources.val.length) :
    ∃ key, work.bound.keys.val[source.val]? = some key ∧ key.2 = (ctx.sources.val.get source).root ∧
      (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row (ClassicalGoldRoleBundle.parameters bundle stage)) world).run.1 = some key.1 ∧
      NativeLookupCommonFirstCut.AtCut first key (ClassicalGoldRoleBundle.parameters bundle stage) := by
  obtain ⟨chosen,selected,slots⟩ := cuts.2.2 index
  have same := input_unique chosen reader
  have actualFirst : ProgramFirstStreamRead.First program world (phase chosen).pending.input := by rw [same]; exact first
  obtain ⟨key,keyAt,root,parameters,computed,atCut,fixed⟩ := slots actualFirst source
  have cached : NativeLookupContextAtFirst.CachedAtFirst program world (phase chosen).pending.input key
      (ClassicalGoldRoleBundle.parameters bundle stage) := ⟨actualFirst,atCut.1,atCut.2.1,atCut.2.2⟩
  rw [same] at cached
  exact ⟨key,keyAt,root,computed,NativeLookupCommonFirstCut.at_cut first key _ cached⟩

theorem source_on_fiber {A : Type} (program : Program A) (bundle : ClassicalGoldRoleBundle.Bundle) (stage : ClassicalGoldRoleBundle.Stage)
    (ctx otherContext : Context) (world other : World) (work otherWork : Prepared)
    (left : NativeGoldLinearProgramViews.Views program ctx world work)
    (right : NativeGoldLinearProgramViews.Views program otherContext other otherWork)
    (leftCuts : OriginalGoldLinearContextCuts.AtFirst program bundle stage ctx world work)
    (rightCuts : OriginalGoldLinearContextCuts.AtFirst program bundle stage otherContext other otherWork)
    (index : Fin work.bound.first.parameters.numVariables.val) (otherIndex : Fin otherWork.bound.first.parameters.numVariables.val)
    (reader : Reader work.bound.first.parameters.width ctx.fieldFuel world work.bound.parent work.compression (run program world).run.2 index.val)
    (otherReader : Reader otherWork.bound.first.parameters.width otherContext.fieldFuel other otherWork.bound.parent otherWork.compression
      (run program other).run.2 otherIndex.val)
    (same : (phase reader).pending.input = (phase otherReader).pending.input)
    (first : ProgramFirstStreamRead.First program world (phase reader).pending.input)
    (fiber : (runPrefix first.position program other).run = (runPrefix first.position program world).run)
    (source : Fin ctx.sources.val.length) (otherSource : Fin otherContext.sources.val.length) (ordinal : source.val = otherSource.val)
    (dummy : NativeRootMessage.Digest) :
    OriginalGoldLinearContextCuts.source bundle stage ctx world dummy (run program world).run.2 source =
      OriginalGoldLinearContextCuts.source bundle stage otherContext other dummy (run program other).run.2 otherSource := by
  have keys := (binding program program ctx otherContext world other work otherWork left right index otherIndex reader otherReader same).1
  have otherFirst : ProgramFirstStreamRead.First program other (phase otherReader).pending.input := by
    rw [←same]
    exact ProgramFirstReadFiber.transport first other fiber
  obtain ⟨key,keyAt,root,computed,atCut⟩ := original_cut program bundle stage ctx world work leftCuts index reader first source
  obtain ⟨otherKey,otherAt,otherRoot,otherComputed,otherCut⟩ :=
    original_cut program bundle stage otherContext other otherWork rightCuts otherIndex otherReader otherFirst otherSource
  have compared : work.bound.keys.val[source.val]? = some otherKey := by rw [keys,ordinal]; exact otherAt
  have sameKey := Option.some.inj (keyAt.symm.trans compared)
  subst otherKey
  have cached : NativeLookupContextAtFirst.CachedAtFirst program other (phase otherReader).pending.input key
      (ClassicalGoldRoleBundle.parameters bundle stage) := ⟨otherFirst,otherCut.1,otherCut.2.1,otherCut.2.2⟩
  rw [←same] at cached
  have atTransport := NativeLookupCommonFirstCut.at_cut (ProgramFirstReadFiber.transport first other fiber) key _ cached
  exact OriginalGoldLinearContextFiber.source program bundle stage ctx otherContext world other first fiber source otherSource key
    root otherRoot computed otherComputed atCut atTransport dummy

end
end FormalProof4FHE.HasteBoots.NativeGoldLinearMatchedSlots
