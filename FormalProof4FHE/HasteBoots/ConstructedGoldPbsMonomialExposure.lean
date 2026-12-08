module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsMonomialPublicSource
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsMonomialExposure
open ConstructedGoldPbsBlindSplit hiding shape
open ConstructedGoldPbsMonomialPublicSource (shape factors)
open ConstructedGoldPbsIncrementSplit (nttRoot)
open NativeFieldRepresentation (goldValue)
open NativeGoldTailSource (fold)
open OracleProgram (run)
noncomputable section

def OpeningError {M : Type} (work : NativeGoldMonomialProgram.Work M) (s : Tables) : Prop :=
  ∃ side : Bool, (if side then work.terminal.last else work.terminal.first).val.map goldValue ≠
    List.ofFn (fold 4 work.claim.query (s.monomial side) 0)

def Algebraic (c : NativeGoldMonomialPreparation.Context) (parent : NativeTranscript.Transcript)
    (machine : NativeGoldPackedZeroVerifier.Machine)
    (world : InputIndexedOracle.World) (s : NativeGoldRelationRecovery.Source shape) : Prop :=
  ∃ info, NativeGoldPackedZeroPreflight.metadata shape = some info ∧
    ∃ admitted draw first initial points,
    ∃ facts : NativeGoldSingleFirstData.Facts world shape c.proof.product machine draw first initial points,
    ∃ equalityDraw, NativeGoldSingleEqualityData.Facts world parent shape machine equalityDraw points ∧
    ∃ count widths, NativeGoldSingleZeroRecovery.EqualityMiss shape admitted points facts.equalityCount facts.equalityWidths s ∨
      NativeGoldSingleZeroRecovery.FirstHiding world shape c.proof.product machine info admitted
        draw first initial points facts count widths s ∨
      NativeGoldSingleTailRecovery.RootEvent world shape c.proof.product machine info admitted
        (NativeGoldSingleFirstTailSource.reduced world shape c.proof.product machine draw first initial points facts s)

theorem cases {M : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context M)
    (memory : M) (world : InputIndexedOracle.World) (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix M)
    (result : NativeGoldKeySwitchProgram.Outcome M)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 = .verification prior result)
    (primitive : IsPrimitiveRoot (nttRoot ctx.runtime.tables) (2^11)) (s : Tables)
    (wrong : WrongMonomialProduct (nttRoot ctx.runtime.tables) s ctx) :
    OpeningError prior.work s ∨ ∃ bounded : ∀ r ∈ prior.context.plan.rotations, r.val < 2048,
      Algebraic prior.context prior.work.ntt.parent prior.work.machine.inner world (factors s (NativeGoldMonomialPublicFold.word prior.context.plan bounded (nttRoot ctx.runtime.tables))) := by
  by_cases error : OpeningError prior.work s
  · exact Or.inl error
  right
  obtain ⟨built,planAt,rotations,bounded,publicAt⟩ := ConstructedGoldPbsMonomialPublicSource.terminal ctx memory world prior _ computed primitive
  refine ⟨bounded,?_⟩
  let c := prior.context
  let w := prior.work
  let pub := NativeGoldMonomialPublicFold.word c.plan bounded (nttRoot ctx.runtime.tables)
  have key := ConstructedGoldClassicalKeySwitchEntry.program_origin (ConstructedGoldClassicalStandardEntry.original ctx) memory world prior _ computed
  have mono := ConstructedGoldClassicalMonomialEntry.program_origin _ memory world prior.prior c _ key.1
  have allocation := ConstructedGoldClassicalMonomialEntry.nativeContext_spec _ _ _ mono.2.1
  have origin := NativeGoldMonomialProgram.program_origin c ctx.batch ctx.single prior.prior.progress.memory world w _ mono.2.2
  have geom := ClassicalGoldRoleBundle.stage_geometry ctx.bundle .monomial
  have eqShape := ConstructedGoldPbsMonomialPublicSource.shape_eq c.evaluations
    (by rw [allocation.2.2.2.1]; exact geom.1) (by rw [allocation.2.2.2.1]; exact geom.2.1)
  have checked := (NativeGoldMonomialTerminal.prepare_spec _ _ _ _ _ _ origin.terminal).2.2.2.1
  have machineAt := origin.machine
  rw [eqShape] at checked machineAt
  have finished := origin.finished
  rw [machineAt] at finished
  obtain ⟨info,metaAt,admitted,draw,first,initial,points,facts,eqDraw,eqFacts,count,widths,recover⟩ :=
    NativeGoldSingleZeroRecovery.initialized w.ntt.parent shape c.proof.product c.zeroFuel world [w.claim] finished
  have violated : NativeGoldRelationRecovery.Violated shape admitted (factors s pub) := by
    unfold pub
    change NativeGoldRelationRecovery.Violated shape admitted (factors s (NativeGoldMonomialPublicFold.word prior.context.plan bounded _))
    clear publicAt pub
    revert bounded
    rw [planAt] at rotations ⊢
    intro bounded
    exact ConstructedGoldPbsMonomialPublicSource.violated ctx _ built bounded rotations s _ primitive admitted wrong
  obtain ⟨_,_,sizes,_,_,_⟩ := NativeGoldPackedTerminalMeaning.accepted_reduced shape w.claim _ checked
  have len : w.terminal.publicValue.val.length = 4 := sizes _ (by simp [NativeGoldMonomialTerminal.factors])
  have pubWords : w.terminal.publicValue.val.map goldValue = List.ofFn (fold 4 w.claim.query pub 0) := by
    apply List.ext_getElem (by rw [List.length_map,List.length_ofFn,len])
    intro i left right
    have fit : i < 4 := by simpa only [List.length_ofFn] using right
    have atLane := congrFun publicAt ⟨i,fit⟩
    change goldValue ((w.terminal.publicValue.val[i]?).getD 0) = fold 4 w.claim.query pub 0 ⟨i,fit⟩ at atLane
    simpa only [List.getElem_map,List.getElem_ofFn,NativeGoldAccumulatorEndpointValues.lanes,
      List.getElem?_eq_getElem (len.symm ▸ fit),Option.getD_some] using atLane
  have row (side : Bool) := Classical.not_not.mp (fun h => error ⟨side,h⟩)
  have matched : (NativeGoldMonomialTerminal.factors w.terminal).map (fun r => r.val.map goldValue) =
      List.ofFn (fun i => List.ofFn (fold 4 w.claim.query (factors s pub i) 0)) := by
    change [w.terminal.first.val.map goldValue,w.terminal.publicValue.val.map goldValue,w.terminal.last.val.map goldValue] =
      List.ofFn (fun i : Fin 3 => List.ofFn (fold 4 w.claim.query (factors s pub i) 0))
    rw [show w.terminal.first.val.map goldValue = _ from row false,pubWords,
      show w.terminal.last.val.map goldValue = _ from row true]
    simp only [List.ofFn_succ,List.ofFn_zero]
    rfl
  have charged := recover (factors s pub) violated (NativeGoldSingleTerminalTruth.terminal _ _ _ _ _ _ finished
    draw first initial points facts admitted _ checked _ matched)
  change Algebraic c w.ntt.parent w.machine.inner world (factors s pub)
  rw [machineAt]
  exact ⟨info,metaAt,admitted,draw,first,initial,points,facts,eqDraw,eqFacts,count,widths,charged⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsMonomialExposure
