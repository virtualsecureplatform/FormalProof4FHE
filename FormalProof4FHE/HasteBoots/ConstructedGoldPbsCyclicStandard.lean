module
public import FormalProof4FHE.HasteBoots.NativeGoldAccumulatorCyclicOpenings
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsEndpointWork
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsCyclicStandard
open ConstructedGoldPbsBlindSplit
open ConstructedGoldClassicalStandardEntry (original)
open NativeGoldAccumulatorCyclicMismatch (ciphertext roundTest)
open NativeGoldAccumulatorChallengeBinding (At)
open OracleProgram (run)
noncomputable section

theorem standard_cases {M : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context M)
    (memory : M) (world : InputIndexedOracle.World) (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix M)
    (reached : NativeGoldKeySwitchProgram.Reached M) (work : NativeGoldKeySwitchExtraction.Work)
    (progress : NativeGoldRelationOpenings.Progress M)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 =
      .verification prior (.verification reached (.verification work (.done progress))))
    (dummy : NativeRootMessage.Digest) (history : List NativeTranscript.Observation)
    (wrong : ConstructedGoldPbsEndpointWork.WrongCyclic ctx (tables dummy world history ctx)) :
    let native := ConstructedGoldClassicalAccumulatorEntry.nativeContext (original ctx).monomial.accumulator prior.prior.built prior.prior.radix
    (∃ r ∈ prior.prior.progress.receipts, (r.call.index = 0 ∨ r.call.index = 3) ∧
      let runtime := r.call.context native.tables native.fieldFuel r.before
      ∃ prepared, ConstructedGoldNativeOpening.PublicWrong ctx.bundle .coefficients runtime dummy world r.work prepared history) ∨
    ∃ (i : Fin 19) (a : At M i.val), a.world = world ∧
      (run (NativeGoldAccumulatorProgram.program a.ctx a.choose a.memory) a.world).run.2.Sublist
        (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.2 ∧
      let p := a.difference (NativeGoldAccumulatorOwnerCut.readTables ctx.bundle dummy (roundTest i.val)) history
      p ≠ 0 ∧ p.natDegree ≤ 7 ∧ ∀ lane : Fin 4,
        p.eval ((a.entry.1.state.values[lane.val]?.getD 0 : ℕ) : NativeFields.Goldilocks) = 0 := by
  intro native
  let parent := (original ctx).monomial.accumulator
  have outer := ConstructedGoldClassicalKeySwitchEntry.program_origin (original ctx) memory world prior _ computed
  have mono := ConstructedGoldClassicalMonomialEntry.program_origin (original ctx).monomial memory world prior.prior prior.context _ outer.1
  have acc := ConstructedGoldClassicalAccumulatorEntry.program_origin parent memory world _ _ _ _ _ _ mono.1
  have facts := NativeGoldAccumulatorProgram.initialized _ _ _ _ _ _ acc.2.2
  have width := (ConstructedGoldClassicalAccumulatorEntry.initialized_lanes parent memory world _ _ _ _ _ _ _ mono.1).1
  have size := (ConstructedGoldClassicalAccumulatorEntry.initialized_queries parent memory world _ _ _ _ _ _ _ mono.1).1
  have dims := ConstructedGoldClassicalAccumulatorEntry.initialized_shape parent memory world _ _ _ _ _ _ mono.1
  have frame := (ConstructedGoldClassicalRadixFullFrames.initialized_full (original ctx) memory world prior reached _ computed).1
  have keys := NativeGoldAccumulatorOwnerCut.bound_keys parent _ _ acc.2.1 prior.prior.radix.parent world
    prior.prior.work.queries.bound facts.origin.bound
  let sources := prior.prior.work.queries.bound.keys.val.map fun key => table ctx.bundle dummy history key 4
  have get (j : Fin 4) (src : NativeSharedLookupParent.Oracle NativeGoldBlockCode.Stored) (atSrc : native.sources.val[j.val]? = some src) :
      sources.getD j.val 0 = table ctx.bundle dummy history (contextDigest ctx.bundle world,src.root) 4 := by
    change prior.prior.built.sources.val[j.val]? = some src at atSrc
    simp only [sources,keys,List.getD_eq_getElem?_getD,List.getElem?_map,atSrc,Option.map_some,Option.getD_some]
    rfl
  let data := tables dummy world history ctx
  have binding (side : Bool) (src : NativeSharedLookupParent.Oracle NativeGoldBlockCode.Stored) (atSrc : native.sources.val[if side then 3 else 0]? = some src) :
      src.parameters = ClassicalGoldRoleBundle.parameters ctx.bundle .coefficients ∧
      (if side then data.output else data.input) = table ctx.bundle dummy history (contextDigest ctx.bundle world,src.root) 4 := by
    let j : Fin 4 := ⟨if side then 3 else 0,by cases side <;> decide⟩
    have ids := NativeGoldAccumulatorArithmeticMiss.accumulator_source_at parent _ _ acc.2.1 j src atSrc
    have root : ctx.proof.payload.sources.accumulators.val[j.val]? = some src.root := ids.2
    cases side <;> refine ⟨ids.1,?_⟩
    all_goals
      dsimp [j] at root
      change table _ _ _ (_,List.getD _ _ dummy) 4 = _
      rw [List.getD_eq_getElem?_getD,root,Option.getD_some]
  have srcLen := congrArg List.length (ConstructedGoldClassicalAccumulatorEntry.build_parameters parent _ _ acc.2.1)
  simp only [List.length_map,List.length_cons,List.length_nil] at srcLen
  have getI : sources.getD 0 0 = data.input := by
    have found := List.getElem?_eq_getElem (l := prior.prior.built.sources.val) (i := 0) (by omega)
    exact (get 0 _ found).trans (binding false _ found).2.symm
  have getO : sources.getD 3 0 = data.output := by
    have found := List.getElem?_eq_getElem (l := prior.prior.built.sources.val) (i := 3) (by omega)
    exact (get 3 _ found).trans (binding true _ found).2.symm
  obtain bad | zero := NativeGoldAccumulatorCyclicOpenings.accepted_cases native ctx.batch prior.prior.radix.memory world _ _
    acc.2.2 (facts.width.symm.trans width) (facts.draws.symm.trans size) dims.1 dims.2.2.1
    (dims.2.1.le.trans (by decide : 728 ≤ 1024)) ctx.bundle dummy history data.input data.output binding
  · exact Or.inl bad
  right
  have obj := ConstructedGoldClassicalAccumulatorEntry.build_spec parent _ _ acc.2.1
  have inputs := ConstructedGoldPbsBlindFrontend.inputs ctx memory world prior _ computed
  have init : publicInitial ctx = ciphertext native.initial := by
    unfold publicInitial ciphertext
    rw [inputs]
    change _ = fun half i => NativeFieldRepresentation.goldValue
      (prior.prior.built.initial.val.getD (NativeGoldKeySwitchMeaning.address 1024 half i) 0)
    rw [obj.2.2.2.1]
    rfl
  have fin : ConstructedGoldPbsExperiment.claimedAccumulator ctx = ciphertext native.final := by
    change _ = ciphertext prior.prior.built.final
    rw [obj.2.2.2.2]
    rfl
  have padded : native.shape.paddedRounds.val = 1024 := dims.2.2.1
  have rounds : native.shape.rounds.val = 728 := dims.2.1
  have missed := NativeGoldAccumulatorCyclicMismatch.roots native ctx.batch prior.prior.radix.memory world _ _ acc.2.2
    (facts.width.symm.trans width) (facts.draws.symm.trans size) frame dims.1.le ctx.bundle dummy history
  change (∃ row < 1024, poly (sources.getD 0 0) ((row+1)%1024)-poly (sources.getD 3 0) row ≠
    (if row = native.shape.paddedRounds.val-1 then ciphertext native.initial else 0)-
    (if row = native.shape.rounds.val-1 then ciphertext native.final else 0)) → _ at missed
  obtain ⟨row,err⟩ := not_forall.mp wrong
  have wr : (row = AccumulatorTrace.wrap shape) ↔ row.val = 1023 := Fin.ext_iff
  have en : (row = AccumulatorTrace.last shape) ↔ row.val = 727 := Fin.ext_iff
  change poly data.input ((row.val+1)%1024)-poly data.output row.val ≠ _ at err
  simp only [wr,en,init,fin] at err
  obtain ⟨i,a,hc,hs,hm,hw,hit⟩ := missed ⟨row.val,row.isLt,by simpa only [getI,getO,padded,rounds] using err⟩
    (by change NativeGoldTailSource.fold 4 _ (NativeGoldAccumulatorShiftFold.residual
          (sources.getD 0 0) (sources.getD 3 0) _ _ _ _) 0 = 0
        rwa [getI,getO])
  refine ⟨i,a,hw,?_,hit⟩
  rw [hc,hs,hm,hw]
  exact NativeGoldAccumulatorArithmeticMiss.accumulator_observed ctx memory world prior _ computed

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsCyclicStandard
