module
public import FormalProof4FHE.HasteBoots.NativeGoldSingleFirstTailSource
public import FormalProof4FHE.HasteBoots.NativeGoldSingleFirstPublicEquality
@[expose] public section

/-! Native terminal factor folds and the computed public EQ discharge the
terminal truth obligation of the same recorded tail. No new EQ source, query
or terminal claim is chosen. Initialized callers derive every helper premise
from their actual run and original received factor values. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldSingleTerminalTruth
open NativeGoldPackedShape (Shape Admitted)
open NativeGoldPackedZeroWire (Instance Row)
open NativeGoldPackedZeroVerifier (Machine Draw Subclaim CompletedRound)
open NativeGoldCoefficientsQuery (Pair)
open NativeGoldSingleFirstData (Facts)
open NativeGoldSingleFirstMeaning (equalityPoints)
open NativeGoldPackedFirstReduction (mixingValue)
open NativeGoldPackedExpressionMeaning (arity coefficient factorIndex factorWord)
open NativeGoldPackedTerminalMeaning (fieldVector)
open NativeGoldSingleFirstTailSource (reduced Terminal)
open NativeGoldTailSource (fold extend)
open NativeFieldRepresentation (GoldWord goldValue)
open NativeFields (Goldilocks)
open NativeTranscript (Transcript)
open InputIndexedOracle (World)
noncomputable section

theorem equality_fold (width : ℕ) (pairs : List Pair) (n : ℕ)
    (size : (pairs.map (NativeGoldPackedMeaning.pairValue width)).length = n)
    (points : Fin width → Fin n → Goldilocks) (mixing : Fin width → Fin width → Goldilocks) :
    FlatMatrixFold.foldAll (pairs.map (NativeGoldPackedMeaning.pairValue width))
      (PackedPublicEquality.nativeMixedTable
        (fun point coordinate => points point ⟨coordinate.val,by rw [←size]; exact coordinate.isLt⟩) mixing) =
      fold width pairs (extend width n (PackedPublicEquality.mixedTable points mixing)) 0 := by
  subst n
  change FlatMatrixFold.foldAll (pairs.map (NativeGoldPackedMeaning.pairValue width))
    (PackedPublicEquality.nativeMixedTable points mixing) = _
  rw [PackedPublicEquality.nativeMixedTable_eq_flat,FlatMatrixFold.foldAll_eq_cube]
  refine (congrArg (MatrixFold.foldAll (pairs.map (NativeGoldPackedMeaning.pairValue width))) ?_).trans
    (NativeGoldTailSource.fold_cube width pairs _)
  funext cell
  simpa only [PackedPublicEquality.flatMixedTable,Equiv.symm_apply_apply] using
    (NativeGoldTailSource.extend_index width _ (PackedPublicEquality.mixedTable points mixing) cell).symm

theorem returned (parent : Transcript) (shape : Shape) (proof : Instance) (fuel : ℕ) (world : World) (claim : Subclaim)
    (finished : (NativeGoldSingleZeroVerifier.execute shape proof fuel (NativeGoldSingleZeroVerifier.initial parent shape proof) world).1.inner.control = .finished [claim])
    (draw : Draw) (first : Pair) (initialClaim : List GoldWord) (points : List (List GoldWord))
    (facts : Facts world shape proof (NativeGoldSingleZeroVerifier.execute shape proof fuel (NativeGoldSingleZeroVerifier.initial parent shape proof) world).1.inner
      draw first initialClaim points) :
    let machine := (NativeGoldSingleZeroVerifier.execute shape proof fuel (NativeGoldSingleZeroVerifier.initial parent shape proof) world).1.inner
    claim.query = first::machine.state.tail ∧ machine.state.tail = machine.rounds.map CompletedRound.pair ∧
      machine.state.expected = [claim.expected] := by
  obtain ⟨_,_,_,_,original,contract,_⟩ := NativeGoldSingleZeroReturned.returned parent shape proof fuel world [claim] finished
  have firstSame : original = first := Option.some.inj (contract.firstAt.symm.trans facts.firstAt)
  have query := (contract.dimensions claim List.mem_cons_self).1
  rw [firstSame] at query
  have count : (NativeGoldSingleZeroVerifier.execute shape proof fuel (NativeGoldSingleZeroVerifier.initial parent shape proof) world).1.inner.state.expected.length = 1 := contract.progress.expectedCount
  obtain ⟨expected,expectedAt⟩ := List.length_eq_one_iff.mp count
  have ordered := contract.ordered
  rw [facts.equalities,expectedAt] at ordered
  simp only [List.zip_cons_cons,List.zip_nil_left] at ordered
  cases ordered with
  | cons head tail =>
      exact ⟨query,contract.progress.tail,expectedAt.trans (congrArg (fun row => [row]) head.2.1.symm)⟩

theorem public_equality (parent : Transcript) (shape : Shape) (proof : Instance) (fuel : ℕ) (world : World) (claim : Subclaim)
    (finished : (NativeGoldSingleZeroVerifier.execute shape proof fuel (NativeGoldSingleZeroVerifier.initial parent shape proof) world).1.inner.control = .finished [claim])
    (draw : Draw) (first : Pair) (initialClaim : List GoldWord) (points : List (List GoldWord))
    (facts : Facts world shape proof (NativeGoldSingleZeroVerifier.execute shape proof fuel (NativeGoldSingleZeroVerifier.initial parent shape proof) world).1.inner
      draw first initialClaim points) :
    let machine := (NativeGoldSingleZeroVerifier.execute shape proof fuel (NativeGoldSingleZeroVerifier.initial parent shape proof) world).1.inner
    claim.equality.map goldValue = List.ofFn (fold shape.width.val machine.state.tail
      (extend shape.width.val (shape.numVariables.val-1)
        (PackedPublicEquality.mixedTable (equalityPoints shape points facts.equalityCount facts.equalityWidths)
          (mixingValue shape.width.val machine.state.mixing facts.mixingSize))) 0) := by
  obtain ⟨_,_,_,oldPoints,oldFacts,meaning⟩ := NativeGoldSingleFirstPublicEquality.initialized parent shape proof fuel world claim finished
  have samePoints : oldPoints = points := (List.cons.inj (oldFacts.equalities.symm.trans facts.equalities)).1
  subst oldPoints
  have size : ((NativeGoldSingleZeroVerifier.execute shape proof fuel (NativeGoldSingleZeroVerifier.initial parent shape proof) world).1.inner.state.tail.map
      (NativeGoldPackedMeaning.pairValue shape.width.val)).length = shape.numVariables.val-1 := by
    rw [List.length_map]
    exact facts.tailSize
  exact meaning.trans (congrArg List.ofFn (equality_fold shape.width.val _ _ size _ _))

theorem factor_values (shape : Shape) (factors : List Row) (count : factors.length = shape.numFactors.val)
    (widths : ∀ row ∈ factors, row.val.length = shape.width.val)
    (expected : Fin shape.numFactors.val → Fin shape.width.val → Goldilocks)
    (matching : factors.map (fun row => row.val.map goldValue) = List.ofFn (fun factor => List.ofFn (expected factor))) :
    ∀ factor lane, goldValue (factorWord shape factors count widths factor lane) = expected factor lane := by
  intro factor lane
  have inside : factor.val < factors.length := by rw [count]; exact factor.isLt
  have atFactor := congrArg (fun rows => rows[factor.val]?) matching
  simp only [List.getElem?_map,List.getElem?_eq_getElem inside,List.getElem?_ofFn,
    dite_eq_left factor.isLt,Option.map_some,Option.some.injEq] at atFactor
  have atLane := congrArg (fun row => row[lane.val]?) atFactor
  have laneInside : lane.val < (factors[factor.val]'inside).val.length := by rw [widths _ (List.getElem_mem inside)]; exact lane.isLt
  simpa only [List.getElem?_map,List.getElem?_eq_getElem laneInside,List.getElem?_ofFn,
    dite_eq_left lane.isLt,Option.map_some,Option.some.injEq,factorWord] using atLane

theorem terminal (parent : Transcript) (shape : Shape) (proof : Instance) (fuel : ℕ) (world : World) (claim : Subclaim)
    (finished : (NativeGoldSingleZeroVerifier.execute shape proof fuel (NativeGoldSingleZeroVerifier.initial parent shape proof) world).1.inner.control = .finished [claim])
    (draw : Draw) (first : Pair) (initialClaim : List GoldWord) (points : List (List GoldWord))
    (facts : Facts world shape proof (NativeGoldSingleZeroVerifier.execute shape proof fuel (NativeGoldSingleZeroVerifier.initial parent shape proof) world).1.inner
      draw first initialClaim points) (admitted : Admitted shape) (factors : List Row)
    (checked : NativeGoldPackedTerminal.check shape claim factors = true)
    (source : Fin shape.numFactors.val → ℕ → Fin shape.width.val → Goldilocks)
    (matching : factors.map (fun row => row.val.map goldValue) = List.ofFn (fun factor => List.ofFn (fold shape.width.val claim.query (source factor) 0))) :
    Terminal world shape proof (NativeGoldSingleZeroVerifier.execute shape proof fuel (NativeGoldSingleZeroVerifier.initial parent shape proof) world).1.inner
      admitted draw first initialClaim points facts source := by
  obtain ⟨queryAt,tailAt,expectedAt⟩ := returned parent shape proof fuel world claim finished draw first initialClaim points facts
  have equality := public_equality parent shape proof fuel world claim finished draw first initialClaim points facts
  obtain ⟨_,count,widths,equalitySize,expectedSize,accepted⟩ := NativeGoldPackedTerminalMeaning.accepted_reduced shape claim factors checked
  have values := factor_values shape factors count widths _ matching
  have equalityValue : fieldVector shape.width.val claim.equality equalitySize = _ :=
    List.ofFn_injective ((NativeGoldSingleRoundMeaning.fieldVector_rebuild _ _ _).trans equality)
  unfold Terminal
  rw [expectedAt]
  apply (NativeGoldTailSource.truth_single _ _ _ _ _ _ _).mpr
  rw [←NativeGoldSingleRoundMeaning.fieldVector_rebuild shape.width.val claim.expected expectedSize]
  apply congrArg List.ofFn
  rw [NativeGoldTailSource.sum_zero]
  funext lane
  have result := congrFun accepted lane
  rw [equalityValue] at result
  refine result.symm.trans ?_
  congr 1
  funext factor
  cases factor with
  | inl factor =>
      change goldValue (factorWord shape factors count widths factor lane) =
        fold shape.width.val _ (NativeGoldTailSource.step shape.width.val first (source factor)) 0 lane
      rw [values factor lane,queryAt,←tailAt]
      rfl
  | inr equality =>
      rw [←tailAt]
      rfl

end
end FormalProof4FHE.HasteBoots.NativeGoldSingleTerminalTruth
