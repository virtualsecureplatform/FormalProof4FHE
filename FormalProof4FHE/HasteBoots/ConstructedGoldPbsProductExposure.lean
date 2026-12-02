module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsIncrementSplit
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProductCandidates
@[expose] public section

/-! Deterministic exposure of `WrongProduct` of the key-product relation of
the final key switch. The candidate tables of the 27 factors are the tables
of the factor views frozen in the ambient history, read in the natural
cell/lane order of the ZeroCheck (`source`).

Claimed: for an accepted key-switch entry run with thirteen digits and views
of all 27 factor openings, `WrongProduct` implies that some factor opening
claims a value different from the evaluation of its view table
(`OpeningError`), or that the product ZeroCheck has, for the fixed candidate
tables `source`, an equality-point miss, a first-reduction hiding event or a
tail-round root event (`Algebraic`). All 27 openings use the single query
returned by the ZeroCheck, and the expression is the compiled digit/key sum
minus the result factor.

Not claimed: any probability bound. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsProductExposure
open ConstructedGoldPbsIncrementSplit (Factor Factors WrongProduct digitRows keyRows resultRows flat)
open ConstructedGoldClassicalKeySwitchEntry (Context Prefix program nativeContext)
open ConstructedGoldClassicalExtractionSourceOutput (radius)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work)
open NativeGoldRelationOpenings (Progress)
open NativeGoldKeySwitchProductCandidates (natural)
open NativeGoldKeySwitchMeaning (address)
open NativeFields (Goldilocks)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

/-- Inside the table, the flat scalar reading is the natural cell/lane reading. -/
theorem flat_natural {n w : ℕ} (table : MatrixFold.Cube n → Fin w → Goldilocks) (width : ℕ) (same : w = width) (position : ℕ)
    (inside : position < 2^n*w) (lane : position%width < width) :
    flat table position = natural table width (position/width) ⟨position%width,lane⟩ := by
  subst same
  unfold flat natural
  rw [dite_eq_left inside,dite_eq_left ⟨Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact inside),lane⟩]

theorem flat_outside {n w : ℕ} (table : MatrixFold.Cube n → Fin w → Goldilocks) (position : ℕ)
    (outside : ¬position < 2^n*w) : flat table position = 0 := by
  unfold flat
  rw [dite_eq_right outside]

variable {Memory : Type} {dummy : Digest} {ctx : Context Memory} {world : World} {prior : Prefix Memory}
  {reached : Reached Memory} {history : List Observation}

/-- The claimed value of a factor opening is not the evaluation of the table
of its view. -/
def OpeningError {slot : ℕ} (factor : Factor dummy ctx world prior reached history slot) : Prop :=
  SingleOpeningRectangularData.claimed
      (factor.receipt.call.context reached.product.context.tables reached.product.context.fieldFuel factor.receipt.before) ≠
    matrixEvaluation
      (SingleOpeningRectangularData.left
        (factor.receipt.call.context reached.product.context.tables reached.product.context.fieldFuel factor.receipt.before)
        world factor.receipt.work factor.view.prepared)
      (SingleOpeningRectangularData.right
        (factor.receipt.call.context reached.product.context.tables reached.product.context.fieldFuel factor.receipt.before)
        world factor.receipt.work factor.view.prepared)
      (factor.view.table radius)

/-- Candidate tables of the product ZeroCheck: the view tables of the 27
factor openings in natural cell/lane order. -/
def source (factors : Factors dummy ctx world prior reached history) :
    NativeGoldRelationRecovery.Source reached.product.context.shape :=
  fun factor => if inside : factor.val < 27 then
      natural (NativeGoldSingleSourceMeaning.View.cube (factors ⟨factor.val,inside⟩).view radius) reached.product.context.shape.width.val
    else fun _ _ => 0

theorem source_slot (factors : Factors dummy ctx world prior reached history) (slot : Fin 27)
    (bound : slot.val < reached.product.context.shape.numFactors.val) :
    source factors ⟨slot.val,bound⟩ = natural (NativeGoldSingleSourceMeaning.View.cube (factors slot).view radius)
      reached.product.context.shape.width.val := by
  simp only [source,Fin.is_lt,↓reduceDIte,Fin.eta]

/-- The three events of the product ZeroCheck for the candidate tables. -/
def Algebraic (factors : Factors dummy ctx world prior reached history) : Prop :=
  ∃ info, ∃ admitted : NativeGoldPackedShape.Admitted reached.product.context.shape, ∃ draw first initial points,
    ∃ facts : NativeGoldSingleFirstData.Facts world reached.product.context.shape reached.product.context.proof.zero
        reached.product.machine.inner draw first initial points,
      ∃ (count : reached.product.context.proof.zero.first.val.length = reached.product.context.shape.width.val)
        (widths : ∀ message ∈ reached.product.context.proof.zero.first.val, message.val.length = info.degree+1),
        NativeGoldRelationRecovery.Algebraic world reached.product.context reached.product.machine.inner info admitted
          draw first initial points facts count widths (source factors)

/-- `WrongProduct` of an accepted run is an opening error of some factor or
an event of the product ZeroCheck for the candidate tables. -/
theorem exposure (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    (digits : reached.product.front.bound.digits.val = 13)
    (factors : Factors dummy ctx world prior reached history) (wrong : WrongProduct factors) :
    (∃ slot, OpeningError (factors slot)) ∨ Algebraic factors := by
  classical
  let single := ctx.monomial.accumulator.radix.ntt.single
  let batch := ctx.monomial.accumulator.radix.ntt.batch
  have outer := ConstructedGoldClassicalKeySwitchEntry.program_origin ctx memory world prior _ computed
  have native := NativeGoldKeySwitchProgram.program_origin (nativeContext ctx prior) single batch prior.progress.memory world reached _ outer.2
  have front := NativeGoldKeySwitchPrefix.program_origin (nativeContext ctx prior).front single batch prior.progress.memory world
    reached.product.front reached.product.ntt reached.product.context _ native.front
  have assembled := NativeGoldKeySwitchPrefix.productContext_spec _ _ _ _ front.assembled
  have count27 : reached.product.context.shape.numFactors.val = 27 := by
    rw [NativeGoldKeySwitchWire.productShape_count _ _ _ assembled.1,digits]
  obtain ⟨info,_,admitted,draw,first,initial,points,facts,_,_,count,widths,length,recovery⟩ :=
    NativeGoldRelationRecovery.initialized reached.product.context single reached.product.ntt.memory world
      reached.product.prepared reached.product.machine reached.product.claim reached.product.query reached.product.parent
      reached.product.progress front.verified
  have models := (NativeGoldRelationAccepted.algebra_contract reached.product.context single reached.product.ntt.memory world
    reached.product.prepared reached.product.machine reached.product.claim reached.product.query reached.product.parent
    reached.product.progress front.verified).2.2.2.1
  have preflight := NativeGoldRelationAccepted.source_origin reached.product.context single reached.product.ntt.memory world
    reached.product.prepared reached.product.machine reached.product.claim reached.product.query reached.product.parent
    reached.product.progress front.verified
  have valueCount := ((NativeGoldRelationPreflight.initialCheck_iff _ _ _ _).mp preflight.1).2.2.2.1
  have sourceWidths := ((NativeGoldRelationPreflight.sourceCheck_iff _ _).mp preflight.2.1).2.2.2
  have calls : ∀ slot : Fin 27,
      reached.product.context.sources.val[slot.val]? = some (factors slot).receipt.call.source ∧
      reached.product.context.proof.values.val[slot.val]? = some (factors slot).receipt.call.value ∧
      (factors slot).receipt.call.query = reached.product.query := by
    intro slot
    have call := NativeGoldKeySwitchProductCandidates.receipt_call reached.product.context single reached.product.ntt.memory world
      reached.product.prepared reached.product.machine reached.product.claim reached.product.query reached.product.parent
      reached.product.progress front.verified (factors slot).receipt (factors slot).member
    rw [(factors slot).index] at call
    exact call
  have widthAt : ∀ slot : Fin 27, (factors slot).receipt.call.source.parameters.width.val = reached.product.context.shape.width.val :=
    fun slot => congrArg (·.val) (sourceWidths _ (List.mem_of_getElem? (calls slot).1)).2
  have modelsAt : ∀ slot : Fin 27, (factors slot).receipt.call.query.models = reached.product.claim.query :=
    fun slot => (congrArg (·.models) (calls slot).2.2).trans models
  have sizeAt : ∀ slot : Fin 27, 2^(factors slot).receipt.call.query.models.length*
      (factors slot).receipt.call.source.parameters.width.val =
      2^reached.product.claim.query.length*reached.product.context.shape.width.val := by
    intro slot
    rw [modelsAt slot,widthAt slot]
  by_cases errors : ∃ slot, OpeningError (factors slot)
  · exact Or.inl errors
  right
  refine ⟨info,admitted,draw,first,initial,points,facts,count,widths,recovery (source factors) ?_ ?_⟩
  · intro vanishes
    obtain ⟨half,differs⟩ := wrong
    obtain ⟨index,differs⟩ := Function.ne_iff.mp differs
    rw [Finset.sum_apply] at differs
    simp only [Pi.mul_apply] at differs
    apply differs
    let position := address (2^10) half index
    by_cases inside : position < 2^reached.product.claim.query.length*reached.product.context.shape.width.val
    · have positive : 0 < reached.product.context.shape.width.val :=
        Nat.pos_of_ne_zero (by intro zero; rw [zero] at inside; simp at inside)
      let lane : Fin reached.product.context.shape.width.val :=
        ⟨position%reached.product.context.shape.width.val,Nat.mod_lt _ positive⟩
      have cellBound : position/reached.product.context.shape.width.val < 2^(reached.product.context.shape.numVariables.val-1+1) := by
        rw [← length]
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact inside)
      let cell : Fin (2^(reached.product.context.shape.numVariables.val-1+1)) :=
        ⟨position/reached.product.context.shape.width.val,cellBound⟩
      let split := (FlatMatrixFold.index (reached.product.context.shape.numVariables.val-1+1)).symm cell
      have located : 2*(FlatMatrixFold.index (reached.product.context.shape.numVariables.val-1) split.2).val+(if split.1 then 1 else 0) =
          position/reached.product.context.shape.width.val := by
        have same := congrArg Fin.val ((FlatMatrixFold.index (reached.product.context.shape.numVariables.val-1+1)).apply_symm_apply cell)
        change (FlatMatrixFold.index (reached.product.context.shape.numVariables.val-1+1) (split.1,split.2)).val = _ at same
        rw [FlatMatrixFold.index_succ_val] at same
        exact same
      have checked : PackedSumcheckRound.expression (NativeGoldPackedExpressionMeaning.arity reached.product.context.shape)
          (NativeGoldPackedExpressionMeaning.coefficient reached.product.context.shape)
          (NativeGoldPackedExpressionMeaning.factorIndex reached.product.context.shape admitted)
          (fun factor => source factors factor (position/reached.product.context.shape.width.val) lane) = 0 := by
        have raw := vanishes split.1 split.2 lane
        simp only [NativeGoldTailSource.roundTables,located] at raw
        exact raw
      rw [NativeGoldKeySwitchProductCandidates.expression_values _ _ _ assembled.1 admitted _ lane,digits] at checked
      have got : ∀ slot : Fin 27,
          NativeGoldKeySwitchProductCandidates.get (fun factor => source factors factor (position/reached.product.context.shape.width.val) lane) slot.val =
            (factors slot).rows (2^10) half index := by
        intro slot
        have bound : slot.val < reached.product.context.shape.numFactors.val := by rw [count27]; exact slot.isLt
        unfold NativeGoldKeySwitchProductCandidates.get
        rw [dite_eq_left bound]
        change source factors ⟨slot.val,bound⟩ (position/reached.product.context.shape.width.val) lane = _
        rw [source_slot factors slot bound]
        exact (flat_natural _ _ (widthAt slot) position (lt_of_lt_of_eq inside (sizeAt slot).symm) lane.isLt).symm
      have listed : ((List.range 13).map (fun level =>
          NativeGoldKeySwitchProductCandidates.get (fun factor => source factors factor (position/reached.product.context.shape.width.val) lane) (2*level) *
            NativeGoldKeySwitchProductCandidates.get (fun factor => source factors factor (position/reached.product.context.shape.width.val) lane) (2*level+1))).sum =
          ∑ level : Fin 13, digitRows factors level half index * keyRows factors level half index := by
        rw [← List.sum_ofFn]
        congr 1
        apply List.ext_getElem (by simp only [List.length_map,List.length_range,List.length_ofFn])
        intro level left right
        have small : level < 13 := by simpa only [List.length_ofFn] using right
        simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
        rw [got ⟨2*level,by omega⟩,got ⟨2*level+1,by omega⟩]
        rfl
      rw [listed,got ⟨26,by decide⟩] at checked
      exact (sub_eq_zero.mp checked).symm
    · have zero : ∀ slot : Fin 27, (factors slot).rows (2^10) half index = 0 := fun slot =>
        flat_outside _ position (fun bound => inside (lt_of_lt_of_eq bound (sizeAt slot)))
      have left : resultRows factors half index = 0 := zero ⟨26,by decide⟩
      rw [left]
      symm
      apply Finset.sum_eq_zero
      intro level _
      have digit : digitRows factors level half index = 0 := zero _
      rw [digit,zero_mul]
  · unfold NativeGoldRelationRecovery.Matched
    apply List.ext_getElem (by rw [List.length_map,List.length_ofFn,valueCount])
    intro index left right
    have bound : index < 27 := by
      rw [← count27]
      simpa only [List.length_ofFn] using right
    let slot : Fin 27 := ⟨index,bound⟩
    have inValues : index < reached.product.context.proof.values.val.length := by simpa only [List.length_map] using left
    have value : reached.product.context.proof.values.val[index] = (factors slot).receipt.call.value :=
      Option.some.inj ((List.getElem?_eq_getElem inValues).symm.trans (calls slot).2.1)
    simp only [List.getElem_map,List.getElem_ofFn]
    rw [value]
    rw [source_slot factors slot (by rw [count27]; exact bound)]
    have agree := Classical.not_not.mp (fun error => errors ⟨slot,error⟩)
    exact (NativeGoldSingleSourceMeaning.View.claim_words_eq_fold (factors slot).view ((factors slot).view.table radius) agree).trans
      (NativeGoldKeySwitchProductCandidates.natural_fold (widthAt slot) _ _ (modelsAt slot)
        (NativeGoldSingleSourceMeaning.View.cube (factors slot).view radius)).symm

/-- Standard entry: the digit count is thirteen. -/
theorem standard (ctx : ConstructedGoldClassicalStandardEntry.Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 =
      .verification prior (.verification reached (.verification work (.done progress))))
    (factors : Factors dummy (ConstructedGoldClassicalStandardEntry.original ctx) world prior reached history)
    (wrong : WrongProduct factors) :
    (∃ slot, OpeningError (factors slot)) ∨ Algebraic factors :=
  exposure (ConstructedGoldClassicalStandardEntry.original ctx) memory world prior reached work progress computed
    (ConstructedGoldPbsIncrementSplit.standard_digits ctx memory world prior reached work progress computed) factors wrong

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsProductExposure
