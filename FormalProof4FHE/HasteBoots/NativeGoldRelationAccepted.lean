module
public import FormalProof4FHE.HasteBoots.NativeGoldRelationVerification
@[expose] public section

/-! Acceptance of the actual single canonical relation implies original
source context/root binding, single ZeroCheck completion, the raw terminal
identity and one accepted native PCS call per original factor. Every
receipt belongs to this same execution, including repeated sources. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldRelationAccepted
open NativeGoldRelationVerification
open NativeGoldRelationPreflight (Prepared)
open NativeGoldSingleZeroVerifier (Machine)
open NativeGoldPackedZeroVerifier (Subclaim)
open NativeGoldPcsWire (Query)
open NativeTranscript (Transcript)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

theorem source_origin {Memory : Type} (ctx : Context) (choose : NativeGoldPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (prepared : Prepared) (machine : Machine) (claim : Subclaim) (query : Query) (parent : Transcript)
    (progress : NativeGoldRelationOpenings.Progress Memory)
    (executed : (run (program ctx choose memory) world).run.1 = .verification prepared machine claim query parent (.done progress)) :
    NativeGoldRelationPreflight.initialCheck ctx.shape ctx.sources ctx.proof.values ctx.proof.openings.val.length = true ∧
      NativeGoldRelationPreflight.sourceCheck ctx.shape ctx.sources = true ∧
      prepared.parent = NativeGoldRelationPreflight.bindSources ctx.parent ctx.shape prepared.keys ∧
      List.Forall₂ (fun source key =>
        (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row source.parameters) world).run.1 = some key.1 ∧
          key.2 = source.root) ctx.sources.val prepared.keys.val := by
  obtain ⟨before,preflight,_,_,_,_,_⟩ := program_origin ctx choose memory world prepared machine claim query parent _ executed
  have origin := NativeGoldRelationPreflight.begin_origin NativeGoldBlockCode.description.row ctx.parent ctx.shape ctx.sources
    ctx.proof.values ctx.proof.openings.val.length world before prepared preflight
  exact ⟨origin.1,origin.2.1,origin.2.2.2.1,
    NativeRegistryAncestry.contexts_order NativeGoldBlockCode.description.row ctx.sources.val world prepared.keys.val origin.2.2.1⟩

theorem algebra_contract {Memory : Type} (ctx : Context) (choose : NativeGoldPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (prepared : Prepared) (machine : Machine) (claim : Subclaim) (query : Query) (parent : Transcript)
    (progress : NativeGoldRelationOpenings.Progress Memory)
    (executed : (run (program ctx choose memory) world).run.1 = .verification prepared machine claim query parent (.done progress)) :
    machine.inner.control = .finished [claim] ∧ NativeGoldPackedTerminal.check ctx.shape claim ctx.proof.values.val = true ∧
      parent = NativeGoldRelationTerminal.bindValues machine.inner.state.transcript ctx.proof.values ∧ query.models = claim.query ∧
      ∃ (geometry : NativeGoldPackedZeroDimensions.Geometry (NativeGoldSingleZeroVerifier.statement ctx.shape) (NativeGoldSingleZeroVerifier.certificate ctx.proof.zero))
        (first : NativeGoldCoefficientsQuery.Pair), NativeGoldPackedZeroReturned.Contract geometry machine.inner first [claim] := by
  obtain ⟨_,_,machineAt,finished,terminal,converted,_⟩ := program_origin ctx choose memory world prepared machine claim query parent _ executed
  have checked := NativeGoldRelationTerminal.terminal_spec machine.inner.state.transcript parent ctx.shape claim ctx.proof.values terminal
  have complete : (NativeGoldSingleZeroVerifier.execute ctx.shape ctx.proof.zero ctx.zeroFuel
      (NativeGoldSingleZeroVerifier.initial prepared.parent ctx.shape ctx.proof.zero) world).1.inner.control = .finished [claim] := by
    rw [←machineAt]; exact finished
  obtain ⟨_,_,_,geometry,first,contract,_⟩ := NativeGoldSingleZeroReturned.returned prepared.parent ctx.shape ctx.proof.zero ctx.zeroFuel world [claim] complete
  rw [←machineAt] at contract
  exact ⟨finished,checked.1,checked.2,NativeGoldPcsWire.fromPairs_spec claim.query query converted,geometry,first,contract⟩

theorem opening_order {Memory : Type} (ctx : Context) (choose : NativeGoldPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (prepared : Prepared) (machine : Machine) (claim : Subclaim) (query : Query) (parent : Transcript)
    (progress : NativeGoldRelationOpenings.Progress Memory)
    (executed : (run (program ctx choose memory) world).run.1 = .verification prepared machine claim query parent (.done progress)) :
    progress.receipts.map NativeGoldRelationOpenings.Receipt.call = (items ctx).zipIdx.map
      (fun entry => (⟨entry.2,entry.1.1.1,query,entry.1.1.2,entry.1.2⟩ : NativeGoldRelationOpenings.Call)) := by
  obtain ⟨_,_,_,_,_,_,verified⟩ := program_origin ctx choose memory world prepared machine claim query parent _ executed
  have trace := NativeGoldRelationOpenings.loop_trace ctx.tables query ctx.fieldFuel choose ctx.workerFuel 0 (items ctx) ⟨parent,memory,[]⟩ world
  rw [verified] at trace
  simpa only [List.map_nil,List.nil_append] using trace.done_calls progress rfl

theorem opening_count {Memory : Type} (ctx : Context) (choose : NativeGoldPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (prepared : Prepared) (machine : Machine) (claim : Subclaim) (query : Query) (parent : Transcript)
    (progress : NativeGoldRelationOpenings.Progress Memory)
    (executed : (run (program ctx choose memory) world).run.1 = .verification prepared machine claim query parent (.done progress)) :
    progress.receipts.length = ctx.sources.val.length := by
  have source := (source_origin ctx choose memory world prepared machine claim query parent progress executed).1
  obtain ⟨_,_,sourceCount,valueCount,openingCount,_⟩ := (NativeGoldRelationPreflight.initialCheck_iff _ _ _ _).mp source
  have count := congrArg List.length (opening_order ctx choose memory world prepared machine claim query parent progress executed)
  simpa only [List.length_map,List.length_zipIdx,items,List.length_zip,sourceCount,valueCount,openingCount,Nat.min_self] using count

theorem receipts {Memory : Type} (ctx : Context) (choose : NativeGoldPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (prepared : Prepared) (machine : Machine) (claim : Subclaim) (query : Query) (parent : Transcript)
    (progress : NativeGoldRelationOpenings.Progress Memory)
    (executed : (run (program ctx choose memory) world).run.1 = .verification prepared machine claim query parent (.done progress)) :
    ∀ receipt ∈ progress.receipts,
      NativeGoldRelationOpenings.Checked ctx.tables ctx.fieldFuel choose ctx.workerFuel world receipt ∧
      (run (NativeGoldPcsProgram.program (receipt.call.context ctx.tables ctx.fieldFuel receipt.before) choose ctx.workerFuel receipt.memory) world).run.2.Sublist
        (run (program ctx choose memory) world).run.2 := by
  obtain ⟨_,_,_,_,_,_,verified⟩ := program_origin ctx choose memory world prepared machine claim query parent _ executed
  have trace := NativeGoldRelationOpenings.loop_trace ctx.tables query ctx.fieldFuel choose ctx.workerFuel 0 (items ctx) ⟨parent,memory,[]⟩ world
  rw [verified] at trace
  intro receipt member
  rcases trace.receipts progress rfl receipt member with absent | checked
  · cases absent
  · refine ⟨checked.1,checked.2.trans ?_⟩
    rw [program_observations ctx choose memory world prepared machine claim query parent _ executed]
    exact (List.sublist_append_right _ _).trans (List.sublist_append_right _ _)

/-- The accepted relation opening at an original source position retains
that entire source object, even when multiple roots alias. -/
theorem opening_at_source {Memory : Type} (ctx : Context) (choose : NativeGoldPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (prepared : Prepared) (machine : Machine) (claim : Subclaim)
    (query : Query) (parent : Transcript) (progress : NativeGoldRelationOpenings.Progress Memory)
    (executed : (run (program ctx choose memory) world).run.1 =
      .verification prepared machine claim query parent (.done progress))
    (index : ℕ) (source : NativeSharedLookupParent.Oracle NativeGoldBlockCode.Stored)
    (found : ctx.sources.val[index]? = some source) :
    ∃ receipt : NativeGoldRelationOpenings.Receipt Memory, receipt ∈ progress.receipts ∧
      receipt.call.index = index ∧ receipt.call.source = source ∧ receipt.call.query = query ∧
      ctx.proof.values.val[index]? = some receipt.call.value ∧
      NativeGoldRelationOpenings.Checked ctx.tables ctx.fieldFuel choose ctx.workerFuel world receipt ∧
      (run (NativeGoldPcsProgram.program (receipt.call.context ctx.tables ctx.fieldFuel receipt.before)
        choose ctx.workerFuel receipt.memory) world).run.2.Sublist (run (program ctx choose memory) world).run.2 := by
  obtain ⟨inside, sameSource⟩ := List.getElem?_eq_some_iff.mp found
  have original := (source_origin ctx choose memory world prepared machine claim query parent progress executed).1
  obtain ⟨_, _, sourceCount, valueCount, openingCount, _⟩ :=
    (NativeGoldRelationPreflight.initialCheck_iff _ _ _ _).mp original
  have itemCount : (items ctx).length = ctx.sources.val.length := by
    simp only [items, List.length_zip, sourceCount, valueCount, openingCount, Nat.min_self]
  have inItems : index < (items ctx).length := itemCount.symm ▸ inside
  let item := (items ctx)[index]
  have sourceEq : item.1.1 = source := by
    simpa only [item, items, List.getElem_zip] using sameSource
  have valueInside : index < ctx.proof.values.val.length := by
    rw [valueCount, ← sourceCount]
    exact inside
  have valueAt : ctx.proof.values.val[index]? = some item.1.2 := by
    simp only [List.getElem?_eq_getElem valueInside, item, items, List.getElem_zip]
  have listed : (⟨index, item.1.1, query, item.1.2, item.2⟩ : NativeGoldRelationOpenings.Call) ∈
      progress.receipts.map NativeGoldRelationOpenings.Receipt.call := by
    rw [opening_order ctx choose memory world prepared machine claim query parent progress executed]
    apply List.mem_map.mpr
    refine ⟨(item, index), ?_, rfl⟩
    have atItem := List.getElem_mem (l := (items ctx).zipIdx) (n := index)
      (by simpa only [List.length_zipIdx] using inItems)
    simpa only [List.getElem_zipIdx, Nat.zero_add, item] using atItem
  obtain ⟨receipt, member, same⟩ := List.mem_map.mp listed
  have accepted := receipts ctx choose memory world prepared machine claim query parent progress executed receipt member
  exact ⟨receipt, member, congrArg NativeGoldRelationOpenings.Call.index same,
    (congrArg NativeGoldRelationOpenings.Call.source same).trans sourceEq,
    congrArg NativeGoldRelationOpenings.Call.query same, valueAt.trans
      (congrArg some (congrArg NativeGoldRelationOpenings.Call.value same).symm), accepted.1, accepted.2⟩

end
end FormalProof4FHE.HasteBoots.NativeGoldRelationAccepted
