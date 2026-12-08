module
public import FormalProof4FHE.HasteBoots.NativeGoldMonomialPublicFold
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindProductWork
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsMonomialPublicSource
open ConstructedGoldPbsBlindSplit
open ConstructedGoldPbsIncrementSplit (nttRoot)
open NativeGoldMonomialPublicFold (word rotations)
open OracleProgram (run)
noncomputable section

theorem terminal {M : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context M)
    (memory : M) (world : InputIndexedOracle.World) (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix M)
    (result : NativeGoldKeySwitchProgram.Outcome M)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 = .verification prior result)
    (primitive : IsPrimitiveRoot (nttRoot ctx.runtime.tables) (2^11)) :
    publicInputs ctx = some prior.prior.prior.inputs ∧ prior.context.plan = prior.prior.prior.inputs.plan ∧
    prior.context.plan.rotations.length = 728 ∧
    ∃ bounded : ∀ r ∈ prior.context.plan.rotations, r.val < 2048,
      NativeGoldAccumulatorEndpointValues.lanes 4 prior.work.terminal.publicValue.val =
        NativeGoldTailSource.fold 4 prior.work.claim.query (word prior.context.plan bounded (nttRoot ctx.runtime.tables)) 0 := by
  let orig := ConstructedGoldClassicalStandardEntry.original ctx
  let context := prior.context
  let original := orig.monomial.accumulator.radix.ntt
  let before := prior.prior.prior
  have key := ConstructedGoldClassicalKeySwitchEntry.program_origin orig memory world prior _ computed
  have actual := ConstructedGoldClassicalMonomialEntry.program_origin orig.monomial memory world prior.prior context _ key.1
  have allocation := ConstructedGoldClassicalMonomialEntry.nativeContext_spec orig.monomial prior.prior context actual.2.1
  have accumulator := ConstructedGoldClassicalAccumulatorEntry.program_origin orig.monomial.accumulator memory world before prior.prior.shape prior.prior.ntt
    prior.prior.radix prior.prior.built _ actual.1
  have radix := ConstructedGoldClassicalRadixEntry.program_origin orig.monomial.accumulator.radix memory world before prior.prior.shape prior.prior.ntt (.done prior.prior.radix) accumulator.1
  have ntt := ConstructedGoldClassicalNttEntry.program_origin original memory world before prior.prior.shape (.done prior.prior.ntt) radix.1
  have facts := ConstructedGoldClassicalPbsEntry.initialized original.bundle original.id original.lutStep original.repetitions original.binary original.switching
    original.statement original.proof original.runtime original.single memory world before.profile before.parent before.inputs before.binding before.keys before.built
    before.prepared before.machine before.claim before.query before.terminal before.progress ntt.1
  have planned := NativeGoldPublicPlanBounds.build _ original.statement before.inputs facts.2.2.2.1

  have input : publicInputs ctx = some before.inputs := facts.2.2.2.1
  have built := NativeGoldPbsPublicInputs.build_spec _ _ _ facts.2.2.2.1
  have mask : before.inputs.mask.length = 728 := by rw [built.2.2.2.1,List.length_map,List.length_zip,built.1,built.2.1,Nat.min_self]; rfl
  obtain ⟨n,padded,bounds⟩ := NativeGoldMonomialPublicFold.plan_bounds before.inputs.mask mask before.inputs.plan built.2.2.2.2.1
  rw [←allocation.2.2.1] at n padded bounds
  refine ⟨input,allocation.2.2.1,allocation.2.2.1 ▸ planned.2,bounds,?_⟩
  have exec := NativeGoldMonomialProgram.program_origin context ctx.batch ctx.single prior.prior.progress.memory world prior.work _ actual.2.2
  have ready := (NativeGoldMonomialTerminal.prepare_spec _ _ _ _ _ _ exec.terminal).1
  have width : context.evaluations.width = 4 := Fin.ext (by rw [allocation.2.2.2.1]; exact (ClassicalGoldRoleBundle.stage_geometry ctx.bundle .monomial).2.1)
  rw [width,allocation.1] at ready
  exact NativeGoldMonomialPublicFold.evaluate_fold ctx.runtime.tables context.plan n padded bounds _ _ ready primitive

theorem active_poly (plan : NativeGoldPbsPublicInputs.Plan) (bounded : ∀ r ∈ plan.rotations, r.val < 2048)
    (psi : NativeFields.Goldilocks) (primitive : IsPrimitiveRoot psi (2^11))
    (row : Fin 1024) (active : row.val < plan.rotations.length) (half : Bool) :
    poly (word plan bounded psi) row.val half =
      BlindRotationMonomial.powers 10 psi plan.rotations[row.val].val := by
  funext index
  let cell : Fin (2^8) := ⟨index.val/4,by have := index.isLt; omega⟩
  let lane : Fin 4 := ⟨index.val%4,Nat.mod_lt _ (by decide)⟩
  let base := row.val+1024*(if half then 1 else 0)
  have div : (base*1024+index.val)/4 = cell.val+256*base := by dsimp [cell]; omega
  have modAt : (base*1024+index.val)%4 = lane.val := by dsimp [lane]; omega
  have addr : PublicMonomialEvaluation.flatAddress 2 8 cell lane = index := by
    apply Fin.ext
    change index.val%4+4*(index.val/4) = index.val
    omega
  change word plan bounded psi ((base*1024+index.val)/4) ⟨(base*1024+index.val)%4,_⟩ = _
  simp only [div,modAt]
  have coord := congrFun (PackedMonomialLayout.word_coordinate (lanes := 2) (coefficient := 8) (rows := 10)
    psi (rotations plan bounded) cell row half) lane
  rw [PublicMonomialTable.table_active psi primitive _ _ _ active,addr] at coord
  exact coord

/-- A wrong monomial product yields a nonzero product constraint on one
of the verifier's Boolean cells, using the same public table as its terminal. -/
theorem wrong_cell {M : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context M)
    (inputs : NativeGoldPbsPublicInputs.Output) (built : publicInputs ctx = some inputs)
    (bounded : ∀ r ∈ inputs.plan.rotations, r.val < 2048) (count : inputs.plan.rotations.length = 728)
    (source : Tables) (psi : NativeFields.Goldilocks) (primitive : IsPrimitiveRoot psi (2^11))
    (wrong : WrongMonomialProduct psi source ctx) :
    ∃ (cell : Fin (2^19)) (lane : Fin 4),
      source.monomial false cell.val lane * word inputs.plan bounded psi cell.val lane -
        source.monomial true cell.val lane ≠ 0 := by
  obtain ⟨row,half,bad⟩ := wrong
  have inside : row.val < inputs.plan.rotations.length := count.symm ▸ row.isLt
  have rot : publicRotation ctx row.val = inputs.plan.rotations[row.val].val := by
    simp only [publicRotation,built,Option.map_some,Option.getD_some,List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem inside]
  have pub := active_poly inputs.plan bounded psi primitive ⟨row.val,by have := row.isLt; omega⟩ inside half
  rw [rot,←pub] at bad
  obtain ⟨k,diff⟩ := Function.ne_iff.mp bad
  let pos := (row.val+1024*(if half then 1 else 0))*1024+k.val
  have fit : pos / 4 < 2^19 := by dsimp [pos]; have := row.isLt; have := k.isLt; split <;> omega
  refine ⟨⟨pos/4,fit⟩,⟨pos%4,Nat.mod_lt _ (by decide)⟩,?_⟩
  exact fun h => diff (sub_eq_zero.mp h).symm

def shape : NativeGoldPackedShape.Shape :=
  ⟨19,4,3,⟨[(1,⟨[0,1],by decide⟩),(NativeGoldArithmetic.neg 1,⟨[2],by decide⟩)],by decide⟩⟩

theorem shape_eq (pp : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored)
    (n : pp.numVariables.val = 19) (w : pp.width.val = 4) : NativeGoldMonomialWire.productShape pp = shape := by
  unfold NativeGoldMonomialWire.productShape shape
  rw [show pp.numVariables = 19 from Fin.ext n,show pp.width = 4 from Fin.ext w]

open NativeGoldPackedExpressionMeaning (arity coefficient factorIndex)
theorem expression (admitted : NativeGoldPackedShape.Admitted shape) (values : Fin 3 → NativeFields.Goldilocks) :
    PackedSumcheckRound.expression (arity shape) (coefficient shape) (factorIndex shape admitted) values =
      values 0 * values 1 - values 2 := by
  change (∑ term : Fin 2, coefficient shape term * ∏ i, values (factorIndex shape admitted term i)) = _
  rw [Fin.sum_univ_two]
  change NativeFieldRepresentation.goldValue 1 * (∏ i : Fin 2, _) +
    NativeFieldRepresentation.goldValue (NativeGoldArithmetic.neg 1) * (∏ i : Fin 1, _) = _
  rw [Fin.prod_univ_two,Fin.prod_univ_one,NativeGoldArithmetic.neg_value]
  simp only [NativeFieldRepresentation.goldValue,Fin.val_one,Nat.cast_one,one_mul,neg_mul]
  rw [sub_eq_add_neg]
  rfl

def factors (source : Tables) (publicTable : ℕ → Fin 4 → NativeFields.Goldilocks) : NativeGoldRelationRecovery.Source shape :=
  ![source.monomial false,publicTable,source.monomial true]

theorem violated {M : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context M)
    (inputs : NativeGoldPbsPublicInputs.Output) (built : publicInputs ctx = some inputs)
    (bounded : ∀ r ∈ inputs.plan.rotations, r.val < 2048) (count : inputs.plan.rotations.length = 728)
    (source : Tables) (psi : NativeFields.Goldilocks) (primitive : IsPrimitiveRoot psi (2^11))
    (admitted : NativeGoldPackedShape.Admitted shape) (wrong : WrongMonomialProduct psi source ctx) :
    NativeGoldRelationRecovery.Violated shape admitted (factors source (word inputs.plan bounded psi)) := by
  obtain ⟨cell,lane,bad⟩ := wrong_cell ctx inputs built bounded count source psi primitive wrong
  intro vanishes
  let point := (FlatMatrixFold.index 19).symm cell
  have checked := vanishes point.1 point.2 lane
  have loc := congrArg Fin.val ((FlatMatrixFold.index 19).apply_symm_apply cell)
  change (FlatMatrixFold.index (18+1) (point.1,point.2)).val = cell.val at loc
  rw [FlatMatrixFold.index_succ_val] at loc
  let atPoint := fun i : Fin 3 => NativeGoldTailSource.roundTables 4 18
    (factors source (word inputs.plan bounded psi)) i point.1 point.2 lane
  have eq := (expression admitted atPoint).symm.trans checked
  apply bad
  rw [←loc]
  exact eq

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsMonomialPublicSource
