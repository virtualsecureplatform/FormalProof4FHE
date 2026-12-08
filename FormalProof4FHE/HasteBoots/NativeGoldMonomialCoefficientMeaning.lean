module
public import FormalProof4FHE.HasteBoots.NativeGoldMonomialEvaluation
public import FormalProof4FHE.HasteBoots.NativeGoldAccumulatorEndpointValues
public import FormalProof4FHE.HasteBoots.PublicMonomialEvaluation
@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeGoldMonomialCoefficientMeaning
open NativeGoldAccumulatorEndpointValues (lanes)
open NativeGoldCoefficientsQuery (Pair)
open NativeFieldRepresentation (GoldWord goldValue)
open NativeGoldMonomialEvaluation (stage coefficientLoop)
open NativeGoldPackedMeaning (pairValue)
open scoped Matrix
noncomputable section

theorem stage_value (width : ℕ) (pair : Pair) (multiplier : GoldWord) (xs out : List GoldWord)
    (computed : stage width pair multiplier xs = some out) :
    lanes width out = pairValue width pair false *ᵥ lanes width xs +
      goldValue multiplier • (pairValue width pair true *ᵥ lanes width xs) := by
  obtain ⟨zero,atZero,rest⟩ := Option.bind_eq_some_iff.mp computed
  obtain ⟨one,atOne,same⟩ := Option.map_eq_some_iff.mp rest
  subst out
  have z := NativeGoldAccumulatorEndpointValues.accumulate width _ _ _ _ atZero
  have o := NativeGoldAccumulatorEndpointValues.accumulate width _ _ _ _ atOne
  rw [NativeGoldAccumulatorEndpointValues.zero_lanes,zero_add] at z o
  have zsize := NativeGoldMonomialEvaluation.accumulate_length _ _ _ _ _ atZero
  have osize := NativeGoldMonomialEvaluation.accumulate_length _ _ _ _ _ atOne
  funext i
  have hz : i.val < zero.length := zsize.symm ▸ i.isLt
  have ho : i.val < one.length := osize.symm ▸ i.isLt
  change lanes width _ i = (NativeGoldMatrixWeights.value width pair.zero *ᵥ lanes width xs) i +
    goldValue multiplier * (NativeGoldMatrixWeights.value width pair.one *ᵥ lanes width xs) i
  rw [←z,←o]
  have both : i.val < (zero.zip one).length := by rw [List.length_zip]; exact lt_min hz ho
  simp only [lanes,List.getElem?_map,List.getElem?_eq_getElem both,List.getElem_zip,List.getElem?_eq_getElem hz,
    List.getElem?_eq_getElem ho,Option.map_some,Option.getD_some,NativeGoldArithmetic.add_value,NativeGoldArithmetic.mul_value]

theorem coefficient_value (width count : ℕ) (phase : GoldWord) (query : List Pair) (bit : ℕ) (xs out : List GoldWord)
    (remaining : count = query.length + bit)
    (computed : coefficientLoop width count phase query bit xs = some out) :
    lanes width out = PublicMonomialEvaluation.loop (goldValue phase) (query.map (pairValue width)) (lanes width xs) := by
  induction query generalizing bit xs with
  | nil =>
    cases Option.some.inj computed
    rfl
  | cons pair tail ih =>
    obtain ⟨next,atNext,doneAt⟩ := Option.bind_eq_some_iff.mp computed
    rw [ih (bit+1) next (by simp only [List.length_cons] at remaining; omega) doneAt]
    rw [stage_value _ _ _ _ _ atNext,NativeGoldMonomialPower.power_value]
    simp only [List.map_cons,PublicMonomialEvaluation.loop,List.length_map]
    rw [show count-bit = tail.length+1 by simp only [List.length_cons] at remaining; omega]

/-- The calibrated active row starts at the four bit-reversed lanes and
consumes the first eight ordered query pairs. -/
theorem active_row (plan : NativeGoldPbsPublicInputs.Plan) (n : plan.n.val = 1024)
    (root : NativeGoldSolinas.Word) (query : List Pair) (enough : 8 ≤ query.length)
    (position : ℕ) (rotation : NativeUsizeMessage.Usize) (active : plan.rotations[position]? = some rotation)
    (out : List GoldWord) (computed : NativeGoldMonomialEvaluation.row plan 4 root query position = some out) :
    lanes 4 out = PublicMonomialEvaluation.loop (NativeGoldSolinas.value root ^ rotation.val)
      ((query.take 8).map (pairValue 4)) (PublicMonomialEvaluation.base (NativeGoldSolinas.value root ^ rotation.val) 2 8) := by
  unfold NativeGoldMonomialEvaluation.row at computed
  rw [active] at computed
  simp only [n] at computed
  let phase := NativeGoldMonomialPower.power (NativeGoldSolinas.raw root) rotation.val
  let init := List.ofFn (fun i : Fin 4 => NativeGoldMonomialPower.power phase (2*NativeGoldNtt.reverse 10 i.val+1))
  have runAt : coefficientLoop 4 8 phase (query.take 8) 0 init = some out := computed
  have coeff := coefficient_value 4 8 phase (query.take 8) 0 init out (by simp [List.length_take,Nat.min_eq_left enough]) runAt
  have phaseAt : goldValue phase = NativeGoldSolinas.value root ^ rotation.val := NativeGoldMonomialPower.power_value _ _
  rw [phaseAt] at coeff
  rw [coeff]
  congr 1
  funext i
  have address : NativeGoldNtt.reverse 10 i.val = 2^8*(NTTButterfly.outputIndex 2 ((FlatMatrixFold.index 2).symm i)).val := by
    fin_cases i <;> decide +kernel
  simp only [lanes,init,List.getElem?_ofFn,dite_eq_left i.isLt,Option.getD_some,NativeGoldMonomialPower.power_value,phaseAt]
  rw [address]
  rfl

end
end FormalProof4FHE.HasteBoots.NativeGoldMonomialCoefficientMeaning
