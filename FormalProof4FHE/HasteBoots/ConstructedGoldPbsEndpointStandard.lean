module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsEndpointCheck
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindFrontend
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsEndpointStandard
open ConstructedGoldPbsBlindSplit
open ConstructedGoldClassicalStandardEntry (original)
open ConstructedGoldPbsEndpointFirstRead (boundSource boundRow endpoint)
open OracleProgram (run)
noncomputable section

/-- The initial and final equalities in accumulator linkage are covered for
accepted standard PBS executions, using the application's actual public
ciphertexts and the candidate source tables from the machine history. -/
theorem standard_cases {M B : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context M)
    (memory : M) (world : InputIndexedOracle.World) (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix M)
    (reached : NativeGoldKeySwitchProgram.Reached M) (work : NativeGoldKeySwitchExtraction.Work)
    (progress : NativeGoldRelationOpenings.Progress M)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 =
      .verification prior (.verification reached (.verification work (.done progress))))
    (dummy : NativeRootMessage.Digest) (machine : OracleProgram.Program B)
    (observed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.2.Sublist (run machine world).run.2)
    (side : Bool) :
    let history := (run machine world).run.2
    let source := trace (tables dummy world history ctx)
    let native := ConstructedGoldClassicalAccumulatorEntry.nativeContext (original ctx).monomial.accumulator prior.prior.built prior.prior.radix
    (if side then source.output (AccumulatorTrace.last shape) ≠ ConstructedGoldPbsExperiment.claimedAccumulator ctx
      else source.input (AccumulatorTrace.first shape) ≠ publicInitial ctx) →
    (∃ r ∈ prior.prior.progress.receipts, r.call.index = (if side then 3 else 0) ∧
      let runtime := r.call.context native.tables native.fieldFuel r.before
      ∃ prepared, ConstructedGoldNativeOpening.PublicWrong ctx.bundle .coefficients runtime dummy world r.work prepared history) ∨
      ConstructedGoldPbsEndpointKernel.Charged M ctx.bundle dummy machine world := by
  intro history source native different
  let parent := (original ctx).monomial.accumulator
  have outer := ConstructedGoldClassicalKeySwitchEntry.program_origin (original ctx) memory world prior _ computed
  have mono := ConstructedGoldClassicalMonomialEntry.program_origin (original ctx).monomial memory world prior.prior prior.context _ outer.1
  have acc := ConstructedGoldClassicalAccumulatorEntry.program_origin parent memory world _ _ _ _ _ _ mono.1
  have facts := NativeGoldAccumulatorProgram.initialized _ _ _ _ _ _ acc.2.2
  have width := (ConstructedGoldClassicalAccumulatorEntry.initialized_lanes parent memory world _ _ _ _ _ _ _ mono.1).1
  have size := (ConstructedGoldClassicalAccumulatorEntry.initialized_queries parent memory world _ _ _ _ _ _ _ mono.1).1
  have frame := (ConstructedGoldClassicalRadixFullFrames.initialized_full (original ctx) memory world prior reached _ computed).1
  have dims := ConstructedGoldClassicalAccumulatorEntry.initialized_shape parent memory world _ _ _ _ _ _ mono.1
  have historySub := (NativeGoldAccumulatorArithmeticMiss.accumulator_observed ctx memory world prior _ computed).trans observed
  have keys := NativeGoldAccumulatorOwnerCut.bound_keys parent _ _ acc.2.1 prior.prior.radix.parent world
    prior.prior.work.queries.bound facts.origin.bound
  let slot : Fin 4 := ⟨if side then 3 else 0,by cases side <;> decide⟩
  have srcLen := congrArg List.length (ConstructedGoldClassicalAccumulatorEntry.build_parameters parent _ _ acc.2.1)
  simp only [List.length_map,List.length_cons,List.length_nil] at srcLen
  have ltS : slot.val < prior.prior.built.sources.val.length := by have := slot.isLt; omega
  let src := prior.prior.built.sources.val[slot.val]
  have atSrc : native.sources.val[slot.val]? = some src := List.getElem?_eq_getElem ltS
  have ids := NativeGoldAccumulatorArithmeticMiss.accumulator_source_at parent _ _ acc.2.1 slot src atSrc
  have root : ctx.proof.payload.sources.accumulators.val[slot.val]? = some src.root := ids.2
  let boundTables := prior.prior.work.queries.bound.keys.val.map fun key => table ctx.bundle dummy history key 4
  have same : boundSource boundTables side = table ctx.bundle dummy history (contextDigest ctx.bundle world,src.root) 4 := by
    change (prior.prior.work.queries.bound.keys.val.map _).getD slot.val 0 = _
    rw [keys,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_map,List.getElem?_eq_getElem ltS]
    rfl
  apply ConstructedGoldPbsEndpointCheck.accepted_cases native ctx.batch prior.prior.radix.memory world prior.prior.work
    prior.prior.progress acc.2.2 frame (facts.width.symm.trans width) (facts.draws.symm.trans size) dims.1
    (dims.2.1.le.trans (by decide : 728 ≤ 1024)) dims.2.2.2 ctx.bundle dummy machine historySub side
  · intro other hit
    cases Option.some.inj (atSrc.symm.trans hit)
    refine ⟨?_,same⟩
    cases side <;> exact ids.1
  · change poly (boundSource boundTables side) (boundRow native.shape side) ≠ _
    rw [same]
    have obj := ConstructedGoldClassicalAccumulatorEntry.build_spec parent _ _ acc.2.1
    have inputs := ConstructedGoldPbsBlindFrontend.inputs ctx memory world prior _ computed
    have init : native.initial.val = prior.prior.prior.inputs.initial := obj.2.2.2.1
    have fin : native.final = ctx.proof.payload.sources.finalAccumulator := obj.2.2.2.2
    have rows : native.shape.rounds.val = 728 := dims.2.1
    cases side
    · change poly (table _ _ _ (_,ctx.proof.payload.sources.accumulators.val.getD 0 dummy) _) 0 ≠ publicInitial ctx at different
      change ctx.proof.payload.sources.accumulators.val[0]? = some src.root at root
      rw [List.getD_eq_getElem?_getD,root,Option.getD_some] at different
      unfold publicInitial at different
      rw [inputs] at different
      change poly _ 0 ≠ fun half i => NativeFieldRepresentation.goldValue (native.initial.val.getD (NativeGoldKeySwitchMeaning.address 1024 half i) 0)
      rw [init]
      exact different
    · change poly (table _ _ _ (_,ctx.proof.payload.sources.accumulators.val.getD 3 dummy) _) 727 ≠ ConstructedGoldPbsExperiment.claimedAccumulator ctx at different
      change ctx.proof.payload.sources.accumulators.val[3]? = some src.root at root
      rw [List.getD_eq_getElem?_getD,root,Option.getD_some] at different
      change poly _ (native.shape.rounds.val-1) ≠ fun half i => NativeFieldRepresentation.goldValue (native.final.val.getD (NativeGoldKeySwitchMeaning.address 1024 half i) 0)
      rw [rows,fin]
      exact different

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsEndpointStandard
