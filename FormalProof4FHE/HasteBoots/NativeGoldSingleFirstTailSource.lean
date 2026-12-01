module
public import FormalProof4FHE.HasteBoots.NativeGoldSingleFirstHealing
public import FormalProof4FHE.HasteBoots.NativeGoldTailSource
@[expose] public section

/-! The special first phase and all ordinary tail rounds share one source.
Original factors are folded by the actual first pair. The extra factor is
the public equality table built from the actual stored points and mixing.
Only addresses in the remaining Boolean cube enter the claim. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldSingleFirstTailSource
open NativeGoldPackedShape (Shape Admitted)
open NativeGoldPackedZeroWire (Instance)
open NativeGoldPackedZeroVerifier (Machine Draw Subclaim CompletedRound)
open NativeGoldCoefficientsQuery (Pair)
open NativeGoldSingleFirstData (Facts)
open NativeGoldSingleFirstMeaning (equalityPoints challengeWords)
open NativeGoldPackedFirstReduction (mixingValue pointValue)
open NativeGoldPackedExpressionMeaning (arity coefficient factorIndex)
open NativeGoldTailSource (Truth tables step extend)
open NativeFieldRepresentation (GoldWord)
open NativeFields (Goldilocks)
open NativeTranscript (Transcript)
open InputIndexedOracle (World)
noncomputable section

def reduced (world : World) (shape : Shape) (proof : Instance) (machine : Machine) (draw : Draw) (first : Pair)
    (claim : List GoldWord) (points : List (List GoldWord)) (facts : Facts world shape proof machine draw first claim points)
    (source : Fin shape.numFactors.val → ℕ → Fin shape.width.val → Goldilocks) :
    (Fin shape.numFactors.val ⊕ Unit) → ℕ → Fin shape.width.val → Goldilocks :=
  Sum.elim (fun factor => step shape.width.val first (source factor))
    (fun _ => extend shape.width.val (shape.numVariables.val-1)
      (PackedPublicEquality.mixedTable (equalityPoints shape points facts.equalityCount facts.equalityWidths)
        (mixingValue shape.width.val machine.state.mixing facts.mixingSize)))

theorem reduced_cube (world : World) (shape : Shape) (proof : Instance) (machine : Machine) (draw : Draw) (first : Pair)
    (claim : List GoldWord) (points : List (List GoldWord)) (facts : Facts world shape proof machine draw first claim points)
    (source : Fin shape.numFactors.val → ℕ → Fin shape.width.val → Goldilocks) :
    NativeGoldSingleFirstHealing.reducedTables world shape proof machine draw first claim points facts
      (NativeGoldTailSource.roundTables shape.width.val (shape.numVariables.val-1) source) =
      fun factor cell => reduced world shape proof machine draw first claim points facts source factor
        (FlatMatrixFold.index (shape.numVariables.val-1) cell).val := by
  funext factor cell
  cases factor with
  | inl factor =>
      simp only [NativeGoldSingleFirstHealing.reducedTables,reduced,Sum.elim_inl,MatrixFold.foldFirst,
        NativeGoldTailSource.roundTables,Fintype.sum_bool,step,Bool.false_eq_true,ite_false,ite_true,Nat.add_zero]
      exact add_comm _ _
  | inr equality =>
      simp only [NativeGoldSingleFirstHealing.reducedTables,reduced,Sum.elim_inr,NativeGoldTailSource.extend_index]

theorem first_sum (world : World) (shape : Shape) (proof : Instance) (machine : Machine) (admitted : Admitted shape)
    (draw : Draw) (first : Pair) (claim : List GoldWord) (points : List (List GoldWord))
    (facts : Facts world shape proof machine draw first claim points)
    (identity : NativeGoldSingleFirstHealing.SourceIdentity world shape proof machine admitted draw first claim points facts)
    (source : Fin shape.numFactors.val → ℕ → Fin shape.width.val → Goldilocks) :
    NativeGoldTailSource.sum (fun term => arity shape term+1) (coefficient shape)
      (PackedZeroFirst.reducedIndices (arity shape) (factorIndex shape admitted)) shape.width.val (shape.numVariables.val-1)
      (reduced world shape proof machine draw first claim points facts source) =
      PackedZeroFirst.reduce (NativeGoldSingleFirstHealing.honest shape admitted points facts.equalityCount facts.equalityWidths
        (NativeGoldTailSource.roundTables shape.width.val (shape.numVariables.val-1) source))
        (mixingValue shape.width.val machine.state.mixing facts.mixingSize)
        (pointValue shape.width.val (challengeWords shape draw) facts.pointSize) := by
  rw [identity, reduced_cube]
  rfl

def Terminal (world : World) (shape : Shape) (proof : Instance) (machine : Machine) (admitted : Admitted shape)
    (draw : Draw) (first : Pair) (claim : List GoldWord) (points : List (List GoldWord))
    (facts : Facts world shape proof machine draw first claim points)
    (source : Fin shape.numFactors.val → ℕ → Fin shape.width.val → Goldilocks) : Prop :=
  Truth (fun term => arity shape term+1) (coefficient shape) (PackedZeroFirst.reducedIndices (arity shape) (factorIndex shape admitted))
    shape.width.val 0 (tables shape.width.val (machine.rounds.map CompletedRound.pair)
      (reduced world shape proof machine draw first claim points facts source)) machine.state.expected

theorem round_count (parent : Transcript) (shape : Shape) (proof : Instance) (fuel : ℕ) (world : World) (output : List Subclaim)
    (finished : (NativeGoldSingleZeroVerifier.execute shape proof fuel (NativeGoldSingleZeroVerifier.initial parent shape proof) world).1.inner.control = .finished output)
    (draw : Draw) (first : Pair) (claim : List GoldWord) (points : List (List GoldWord))
    (facts : Facts world shape proof (NativeGoldSingleZeroVerifier.execute shape proof fuel (NativeGoldSingleZeroVerifier.initial parent shape proof) world).1.inner
      draw first claim points) :
    (NativeGoldSingleZeroVerifier.execute shape proof fuel (NativeGoldSingleZeroVerifier.initial parent shape proof) world).1.inner.rounds.length = shape.numVariables.val-1 := by
  obtain ⟨_,_,_,_,_,contract,_⟩ := NativeGoldSingleZeroReturned.returned parent shape proof fuel world output finished
  have pairs := congrArg List.length contract.progress.tail
  simp only [List.length_map] at pairs
  exact pairs.symm.trans facts.tailSize

end
end FormalProof4FHE.HasteBoots.NativeGoldSingleFirstTailSource
