module
public import FormalProof4FHE.HasteBoots.NativeGoldMonomialCoefficientMeaning
@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeGoldMonomialRowMeaning
open NativeGoldAccumulatorEndpointValues (lanes)
open NativeGoldPbsPublicInputs (Plan)
open NativeGoldCoefficientsQuery (Pair)
open NativeFieldRepresentation (GoldWord goldValue)
open NativeGoldPackedMeaning (pairValue value)
open NativeFields (Goldilocks)
open scoped Matrix
noncomputable section

def rowValue (plan : Plan) (psi : Goldilocks) (query : List Pair) (position : ℕ) : Fin 4 → Goldilocks :=
  match plan.rotations[position]? with
  | none => 0
  | some rotation => PublicMonomialEvaluation.loop (psi ^ rotation.val)
      ((query.take 8).map (pairValue 4)) (PublicMonomialEvaluation.base (psi ^ rotation.val) 2 8)

theorem rows_value (plan : Plan) (n : plan.n.val = 1024) (root : NativeGoldSolinas.Word)
    (query : List Pair) (enough : 8 ≤ query.length) (out : List GoldWord)
    (computed : NativeGoldMonomialEvaluation.rows plan 4 root query = some out) (position : Fin plan.paddedRounds.val) :
    value ⟨0,4,out⟩ position.val = rowValue plan (NativeGoldSolinas.value root) query position.val := by
  obtain ⟨blocks,atBlocks,same⟩ := Option.map_eq_some_iff.mp computed
  subst out
  have related := NativeGoldNttRelationData.mapM_related _ _ _ atBlocks
  have length : blocks.length = plan.paddedRounds.val := related.length_eq.symm.trans List.length_range
  let block := fun i : Fin plan.paddedRounds.val => blocks[i.val]'(length.symm ▸ i.isLt)
  have ran (i : Fin plan.paddedRounds.val) : NativeGoldMonomialEvaluation.row plan 4 root query i.val = some (block i) := by
    have eq := related.get (i := i.val) (by simp) (length.symm ▸ i.isLt)
    simpa only [List.get_eq_getElem,List.getElem_range] using eq
  let entries := fun (i : Fin plan.paddedRounds.val) (lane : Fin 4) => (block i)[lane.val]?.getD 0
  have words (i : Fin plan.paddedRounds.val) : List.ofFn (entries i) = block i :=
    NativeGoldPackedFold.ofFn_words _ _ (NativeGoldMonomialEvaluation.row_length _ _ _ _ _ _ (ran i))
  have allBlocks : List.ofFn (fun i => List.ofFn (entries i)) = blocks := by
    simp only [words]
    apply List.ext_getElem (by rw [List.length_ofFn,length])
    intro i left right
    rw [List.getElem_ofFn]
  have cell := NativeGoldPackedMeaning.flattened_cell _ _ entries position
  rw [allBlocks,words] at cell
  have semantic := NativeGoldPackedMeaning.cell_value ⟨0,4,blocks.flatten⟩ position.val
  rw [cell] at semantic
  rw [←NativeGoldAccumulatorEndpointValues.lanes_of_map _ _ semantic]
  unfold rowValue
  cases atRotation : plan.rotations[position.val]? with
  | some rotation => exact NativeGoldMonomialCoefficientMeaning.active_row plan n root query enough _ _ atRotation _ (ran position)
  | none =>
    have pad := NativeGoldMonomialEvaluation.row_padding plan 4 root query position.val atRotation
    rw [show block position = List.replicate 4 0 from Option.some.inj ((ran position).symm.trans pad)]
    exact NativeGoldAccumulatorEndpointValues.zero_lanes _

def foldedRows (plan : Plan) (psi : Goldilocks) (query : List Pair) :=
  FlatMatrixFold.foldAll (((query.drop 8).take 10).map (pairValue 4))
    (fun index => rowValue plan psi query index.val)

theorem evaluateRoot_value (plan : Plan) (n : plan.n.val = 1024) (padded : plan.paddedRounds.val = 1024)
    (root : NativeGoldSolinas.Word) (query : List Pair) (length : query.length = 19) (out : List GoldWord)
    (computed : NativeGoldMonomialEvaluation.evaluateRoot plan 4 query 19 root = some out) :
    let half := query[18]'(by omega)
    let v := foldedRows plan (NativeGoldSolinas.value root) query
    lanes 4 out = pairValue 4 half false *ᵥ v + pairValue 4 half true *ᵥ v := by
  intro half v
  unfold NativeGoldMonomialEvaluation.evaluateRoot at computed
  simp only [n,padded] at computed
  obtain ⟨rows,atRows,rest⟩ := Option.bind_eq_some_iff.mp computed
  obtain ⟨vals,atVals,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨h,atHalf,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨acc,atAcc,atOut⟩ := Option.bind_eq_some_iff.mp rest
  let pairs := (query.drop 8).take 10
  have size : pairs.length = 10 := by simp [pairs,length]
  have eval : NativeGoldPackedFold.evaluate ⟨pairs.length,4,rows⟩ pairs = some vals := by rw [size]; exact atVals
  have valid := (NativeGoldPackedFoldQuery.domain _ _ _ eval).2.2
  have field := NativeGoldPackedMeaning.evaluate_value 4 pairs rows vals valid eval
  have equal : lanes 4 vals = v := by
    apply NativeGoldAccumulatorEndpointValues.lanes_of_map
    apply field.trans
    apply congrArg List.ofFn
    apply congrArg (FlatMatrixFold.foldAll (pairs.map (pairValue 4)))
    funext i
    have fit : i.val < plan.paddedRounds.val := by
      exact lt_of_lt_of_eq i.isLt (by rw [List.length_map,size,padded]; decide)
    exact rows_value plan n root query (by omega) rows atRows ⟨i.val,fit⟩
  have same : h = half := by
    change query[18]? = some h at atHalf
    exact (List.getElem?_eq_some_iff.mp atHalf).choose_spec.symm
  subst h
  have zero := NativeGoldAccumulatorEndpointValues.accumulate 4 half.zero vals (List.replicate 4 0) acc atAcc
  have one := NativeGoldAccumulatorEndpointValues.accumulate 4 _ _ _ _ atOut
  rw [NativeGoldAccumulatorEndpointValues.zero_lanes,zero_add,equal] at zero
  rw [one,zero,equal]
  rfl

end
end FormalProof4FHE.HasteBoots.NativeGoldMonomialRowMeaning
