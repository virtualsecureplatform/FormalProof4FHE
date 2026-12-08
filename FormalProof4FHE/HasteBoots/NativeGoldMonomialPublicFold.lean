module
public import FormalProof4FHE.HasteBoots.NativeGoldMonomialRowMeaning
public import FormalProof4FHE.HasteBoots.PackedMonomialLayout
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsIncrementSplit
@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeGoldMonomialPublicFold
open NativeGoldPbsPublicInputs (Plan)
open NativeFieldRepresentation (GoldWord)
open NativeGoldCoefficientsQuery (Pair)
open NativeGoldPackedMeaning (pairValue)
open NativeGoldAccumulatorEndpointValues (lanes)
open NativeGoldMonomialRowMeaning (rowValue foldedRows)
open NativeFields (Goldilocks)
open scoped Matrix
noncomputable section

def rotations (plan : Plan) (bounded : ∀ r ∈ plan.rotations, r.val < 2048) :
    Fin plan.rotations.length → Fin 2048 :=
  fun i => ⟨plan.rotations[i].val,bounded _ (List.getElem_mem _)⟩

def word (plan : Plan) (bounded : ∀ r ∈ plan.rotations, r.val < 2048) (psi : Goldilocks) :
    ℕ → Fin 4 → Goldilocks :=
  PackedMonomialLayout.word (lanes := 2) (coefficient := 8) (rows := 10) psi (rotations plan bounded)

private theorem split_fold (psi : Goldilocks) (front back : List (MatrixFold.Pair (F := Goldilocks) (Lane := Fin 4)))
    (half : MatrixFold.Pair (F := Goldilocks) (Lane := Fin 4)) (c b rounds : ℕ)
    (hc : front.length = c) (hb : back.length = b) (rotation : Fin rounds → Fin (2*(2^(c+2))))
    (primitive : IsPrimitiveRoot psi (2^(c+2+1))) (rows : ℕ → Fin 4 → Goldilocks)
    (agree : ∀ i : Fin (2^b), rows i.val = if h : i.val < rounds then
      PublicMonomialEvaluation.loop (psi^(rotation ⟨i.val,h⟩).val) front
        (PublicMonomialEvaluation.base (psi^(rotation ⟨i.val,h⟩).val) 2 c) else 0) :
    let v := FlatMatrixFold.foldAll back (fun i => rows i.val)
    half false *ᵥ v + half true *ᵥ v =
      FlatMatrixFold.foldAll (front++(back++[half])) (fun i =>
        PackedMonomialLayout.word (lanes := 2) (coefficient := c) (rows := b) psi rotation i.val) := by
  subst c
  subst b
  intro v
  have vec : v = FlatMatrixFold.foldAll back (PublicMonomialEvaluation.optimizedRows psi 2 front rotation) := by
    apply congrArg (FlatMatrixFold.foldAll back)
    funext i
    exact agree i
  rw [vec]
  exact PackedMonomialLayout.evaluate_source psi 2 front back half primitive rotation

theorem evaluateRoot_fold (plan : Plan) (n : plan.n.val = 1024) (padded : plan.paddedRounds.val = 1024)
    (bounded : ∀ r ∈ plan.rotations, r.val < 2048)
    (root : NativeGoldSolinas.Word) (primitive : IsPrimitiveRoot (NativeGoldSolinas.value root) (2^11))
    (query : List Pair) (length : query.length = 19) (out : List GoldWord)
    (computed : NativeGoldMonomialEvaluation.evaluateRoot plan 4 query 19 root = some out) :
    lanes 4 out = NativeGoldTailSource.fold 4 query (word plan bounded (NativeGoldSolinas.value root)) 0 := by
  let psi := NativeGoldSolinas.value root
  let front := (query.take 8).map (pairValue 4)
  let back := ((query.drop 8).take 10).map (pairValue 4)
  let half := query[18]'(by omega)
  have headSize : front.length = 8 := by simp [front,length]
  have rowSize : back.length = 10 := by simp [back,length]
  have rowAt (i : Fin (2^10)) : rowValue plan psi query i.val = if h : i.val < plan.rotations.length then
      PublicMonomialEvaluation.loop (psi^(rotations plan bounded ⟨i.val,h⟩).val) front
        (PublicMonomialEvaluation.base (psi^(rotations plan bounded ⟨i.val,h⟩).val) 2 8) else 0 := by
    unfold rowValue
    split_ifs with h
    · rw [List.getElem?_eq_getElem h]; rfl
    · rw [List.getElem?_eq_none (by omega)]
  have full : (query.take 8) ++ (((query.drop 8).take 10) ++ [half]) = query := by
    have last : query.drop 18 = [half] := by
      rw [List.drop_eq_getElem_cons (show 18 < query.length by omega),List.drop_eq_nil_of_le (by omega : query.length ≤ 18+1)]
    rw [← last,show query.drop 18 = (query.drop 8).drop 10 by rw [List.drop_drop]]
    rw [List.take_append_drop,List.take_append_drop]
  have mapped : front ++ (back ++ [pairValue 4 half]) = query.map (pairValue 4) := by
    simpa only [List.map_append,List.map_cons,List.map_nil,front,back] using congrArg (List.map (pairValue 4)) full
  have result := NativeGoldMonomialRowMeaning.evaluateRoot_value plan n padded root query length out computed
  have foldAt := split_fold psi front back (pairValue 4 half) 8 10 _ headSize rowSize (rotations plan bounded) primitive
    (rowValue plan psi query) rowAt
  have combined := result.trans foldAt
  change lanes 4 out = FlatMatrixFold.foldAll (front++(back++[pairValue 4 half])) (fun i => word plan bounded psi i.val) at combined
  rw [mapped,FlatMatrixFold.foldAll_eq_cube,NativeGoldTailSource.fold_cube] at combined
  exact combined

theorem plan_bounds (mask : List GoldWord) (length : mask.length = 728) (plan : Plan)
    (computed : NativeGoldPbsPublicInputs.plan 1024 mask = some plan) :
    plan.n.val = 1024 ∧ plan.paddedRounds.val = 1024 ∧ ∀ r ∈ plan.rotations, r.val < 2048 := by
  unfold NativeGoldPbsPublicInputs.plan at computed
  obtain ⟨twice,twiceAt,rest⟩ := Option.bind_eq_some_iff.mp computed
  obtain ⟨rot,rotAt,rest⟩ := Option.bind_eq_some_iff.mp rest
  split at rest
  · cases rest
  · rename_i valid
    obtain ⟨pad,padAt,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,_,same⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj same
    have size := NativeGoldPbsPublicInputs.switches_length _ _ _ rotAt
    have padSize := NativeGoldPbsValidation.checked_spec _ _ padAt
    have twiceSize := NativeGoldPbsValidation.checked_spec _ _ twiceAt
    refine ⟨rfl,?_,?_⟩
    · rw [size,length] at padSize
      exact padSize.trans (by decide +kernel)
    · simp only [Bool.or_eq_true,not_or,Bool.not_eq_true',List.any_eq_true,decide_eq_true_eq,not_exists,not_and] at valid
      intro r inside
      have hr := valid.2 r inside
      change twice.val = 2048 at twiceSize
      omega

theorem evaluate_fold (tables : NativeGoldBlockCode.Tables) (plan : Plan) (n : plan.n.val = 1024)
    (padded : plan.paddedRounds.val = 1024) (bounded : ∀ r ∈ plan.rotations, r.val < 2048)
    (query : List Pair) (out : List GoldWord)
    (computed : NativeGoldMonomialEvaluation.evaluate tables plan 4 query = some out)
    (primitive : IsPrimitiveRoot (ConstructedGoldPbsIncrementSplit.nttRoot tables) (2^11)) :
    lanes 4 out = NativeGoldTailSource.fold 4 query (word plan bounded (ConstructedGoldPbsIncrementSplit.nttRoot tables)) 0 := by
  obtain ⟨vars,root,varAt,valid,tableAt,result⟩ := NativeGoldMonomialEvaluation.evaluate_origin _ _ _ _ _ computed
  have varEq : vars = 19 := by
    unfold NativeGoldMonomialWire.variableCount at varAt
    rw [n,padded] at varAt
    exact (Option.some.inj varAt).symm
  subst vars
  have length := of_decide_eq_true (Bool.and_eq_true_iff.mp valid).1
  unfold NativeGoldMonomialWire.table at tableAt
  rw [n] at tableAt
  split at tableAt <;> try contradiction
  split at tableAt <;> try contradiction
  have eq : ConstructedGoldPbsIncrementSplit.nttRoot tables = NativeGoldSolinas.value root := by
    change tables.load 10 = some root at tableAt
    rw [ConstructedGoldPbsIncrementSplit.nttRoot,tableAt]; rfl
  rw [eq] at primitive ⊢
  exact evaluateRoot_fold plan n padded bounded root primitive query length out result

end
end FormalProof4FHE.HasteBoots.NativeGoldMonomialPublicFold
