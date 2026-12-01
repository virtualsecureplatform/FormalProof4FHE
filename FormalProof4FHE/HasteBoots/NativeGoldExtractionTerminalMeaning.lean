module
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction
public import FormalProof4FHE.HasteBoots.NativeGoldPackedFoldQuery
@[expose] public section

/-! Exact field equation checked by native final extraction. Its literal
term/index arrays yield (increment*mask-target)*equality=expected in each
lane. Sizes and term admissibility are derived from successful evaluation. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldExtractionTerminalMeaning
open NativeGoldKeySwitchExtraction (Context Work shape factors)
open NativeGoldMonomialWire (productShape)
open NativeGoldPackedExpressionMeaning (factorWord expression)
open NativeGoldPackedShape (Admitted)
open NativeLookupRequestWire (Row)
open NativeFieldRepresentation (GoldWord goldValue)
open NativeFields (Goldilocks)
open NativeGoldPackedZeroVerifier (Subclaim)
open NativeGoldBlockCode (Stored)
open NativeBrakedownContext (Parameters)
open InputIndexedOracle (World)
open OracleProgram (run)
open scoped BigOperators
noncomputable section

def words (width : ℕ) (row : List GoldWord) (size : row.length = width) : Fin width → Goldilocks :=
  fun lane => goldValue (row[lane.val]'(by rw [size]; exact lane.isLt))
theorem words_ofFn (width : ℕ) (row : List GoldWord) (size : row.length = width) :
    List.ofFn (words width row size) = row.map goldValue := by
  apply List.ext_getElem (by simp only [List.length_ofFn,List.length_map,size])
  intro position inside other
  simp only [List.getElem_ofFn,List.getElem_map,words]
theorem words_eq (width : ℕ) (row : List GoldWord) (size : row.length = width) (expected : Fin width → Goldilocks)
    (computed : row.map goldValue = List.ofFn expected) : words width row size = expected := by
  apply List.ofFn_injective
  rw [words_ofFn,computed]
theorem expression_three (pp : Parameters Stored) (first mask target : Row)
    (admitted : Admitted (productShape pp)) (count : [first,mask,target].length = (productShape pp).numFactors.val)
    (widths : ∀ row ∈ [first,mask,target], row.val.length = pp.width.val) (lane : Fin pp.width.val) :
    expression (productShape pp) admitted [first,mask,target] count widths lane =
      words pp.width.val first.val (widths first (by simp)) lane * words pp.width.val mask.val (widths mask (by simp)) lane -
        words pp.width.val target.val (widths target (by simp)) lane := by
  let term : Fin 2 → Goldilocks := fun index =>
    NativeGoldPackedExpressionMeaning.coefficient (productShape pp) index *
      ∏ position : Fin (NativeGoldPackedExpressionMeaning.arity (productShape pp) index),
        goldValue (factorWord (productShape pp) [first,mask,target] count widths
          (NativeGoldPackedExpressionMeaning.factorIndex (productShape pp) admitted index position) lane)
  change (∑ index : Fin 2, term index) = _
  refine (Fin.sum_univ_two term).trans ?_
  change (1 : Goldilocks) * (∏ position : Fin 2,
      goldValue (factorWord (productShape pp) [first,mask,target] count widths
        (NativeGoldPackedExpressionMeaning.factorIndex (productShape pp) admitted ⟨0,by change 0 < 2; decide⟩ position) lane)) +
    goldValue (NativeGoldArithmetic.neg 1) * (∏ position : Fin 1,
      goldValue (factorWord (productShape pp) [first,mask,target] count widths
        (NativeGoldPackedExpressionMeaning.factorIndex (productShape pp) admitted ⟨1,by change 1 < 2; decide⟩ position) lane)) = _
  rw [Fin.prod_univ_two,Fin.prod_univ_one,NativeGoldArithmetic.neg_value]
  change (1 : Goldilocks) * (words pp.width.val first.val (widths first (by simp)) lane * words pp.width.val mask.val (widths mask (by simp)) lane) +
    (-1 : Goldilocks) * words pp.width.val target.val (widths target (by simp)) lane = _
  ring

theorem checked (pp : Parameters Stored) (claim : Subclaim) (first mask target : Row)
    (computed : NativeGoldPackedTerminal.check (productShape pp) claim [first,mask,target] = true) :
    ∃ (firstSize : first.val.length = pp.width.val) (maskSize : mask.val.length = pp.width.val) (targetSize : target.val.length = pp.width.val)
      (equalitySize : claim.equality.length = pp.width.val) (expectedSize : claim.expected.length = pp.width.val),
      ∀ lane, (words pp.width.val first.val firstSize lane * words pp.width.val mask.val maskSize lane -
        words pp.width.val target.val targetSize lane) * words pp.width.val claim.equality equalitySize lane =
        words pp.width.val claim.expected expectedSize lane := by
  obtain ⟨actual,evaluated,actualSize,equalitySize,expectedSize,lanes⟩ := NativeGoldPackedTerminal.lane_checked _ _ _ computed
  obtain ⟨admitted,count,widths,_,meaning⟩ := NativeGoldPackedExpressionMeaning.evaluate_value _ _ _ evaluated
  have firstSize := widths first (by simp)
  have maskSize := widths mask (by simp)
  have targetSize := widths target (by simp)
  refine ⟨firstSize,maskSize,targetSize,equalitySize,expectedSize,?_⟩
  intro lane
  have evaluated := meaning lane
  rw [expression_three pp first mask target admitted count widths lane] at evaluated
  have answer := lanes lane
  rw [evaluated] at answer
  exact answer
theorem initialized {Memory : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory)
    (world : World) (work : Work) (progress : NativeGoldRelationOpenings.Progress Memory)
    (computed : (run (NativeGoldKeySwitchExtraction.program ctx single memory) world).run.1 = .verification work (.done progress)) :
    ∃ (firstSize : ctx.input.proof.extraction.value.val.length = (ctx.input.parameters 0).width.val)
      (maskSize : work.terminal.mask.val.length = (ctx.input.parameters 0).width.val)
      (targetSize : work.terminal.target.val.length = (ctx.input.parameters 0).width.val)
      (equalitySize : work.claim.equality.length = (ctx.input.parameters 0).width.val)
      (expectedSize : work.claim.expected.length = (ctx.input.parameters 0).width.val),
      ∀ lane, (words _ ctx.input.proof.extraction.value.val firstSize lane * words _ work.terminal.mask.val maskSize lane -
        words _ work.terminal.target.val targetSize lane) * words _ work.claim.equality equalitySize lane =
        words _ work.claim.expected expectedSize lane :=
  checked _ _ _ _ _ (NativeGoldKeySwitchExtraction.initialized ctx single memory world work progress computed).2.1

end
end FormalProof4FHE.HasteBoots.NativeGoldExtractionTerminalMeaning
