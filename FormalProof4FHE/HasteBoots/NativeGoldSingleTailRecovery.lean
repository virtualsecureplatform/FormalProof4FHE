module
public import FormalProof4FHE.HasteBoots.NativeGoldSingleTailCrossing
public import FormalProof4FHE.HasteBoots.NativeGoldSingleRoundHealing
@[expose] public section

/-! Compose an actual claim crossing with the checked original round.
The difference polynomial uses the same source folded by exactly the earlier
pairs. All actual lane challenges are roots of that one nonzero polynomial.
No distribution or security bound on adaptive challenges is assumed. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldSingleTailRecovery
open NativeGoldPackedShape (Shape Admitted)
open NativeGoldPackedZeroWire (Instance)
open NativeGoldPackedZeroVerifier (CompletedRound Subclaim Machine)
open NativeGoldPackedZeroPreflight (Info)
open NativeGoldPackedExpressionMeaning (arity coefficient factorIndex)
open NativeGoldPackedPolynomialSchema (nodes)
open NativeGoldPackedTerminalMeaning (fieldVector)
open NativeGoldSingleTailCrossing (Crossing)
open NativeGoldTailSource (Truth tables step roundTables)
open NativeFieldRepresentation (goldValue)
open NativeFields (Goldilocks)
open NativeTranscript (Transcript)
open InputIndexedOracle (World)
noncomputable section

def RootEvent (world : World) (shape : Shape) (proof : Instance) (machine : Machine) (info : Info) (admitted : Admitted shape)
    (source : (Fin shape.numFactors.val ⊕ Unit) → ℕ → Fin shape.width.val → Goldilocks) : Prop :=
  ∃ front entry back, machine.rounds = front++entry::back ∧ entry.packet.round.val = front.length ∧
    ∃ message prior next, ∃ facts : NativeGoldSingleRoundData.Facts shape proof front.length entry message prior next,
      ∃ messageSize : message.val.length = info.tailDegree+1,
        let sent := NativeGoldBaseInterpolation.polynomial info.tailDegree message.val messageSize
        let honest := PackedSumcheckRound.polynomial (nodes shape admitted) (fun term => arity shape term+1) (coefficient shape)
          (PackedZeroFirst.reducedIndices (arity shape) (factorIndex shape admitted))
          (roundTables shape.width.val back.length (tables shape.width.val (front.map CompletedRound.pair) source))
        NativeGoldPackedZeroFieldInvariant.DrawValid world entry.draw ∧ sent-honest ≠ 0 ∧
          (sent-honest).natDegree ≤ info.tailDegree ∧
          (Finset.univ.filter (fun point : Goldilocks => sent.eval point = honest.eval point)).card ≤ info.tailDegree ∧
          ∀ lane, (sent-honest).eval (fieldVector shape.width.val entry.challenges facts.sampleSize lane) = 0

theorem recover (parent : Transcript) (shape : Shape) (proof : Instance) (fuel : ℕ) (world : World) (output : List Subclaim)
    (finished : (NativeGoldSingleZeroVerifier.execute shape proof fuel (NativeGoldSingleZeroVerifier.initial parent shape proof) world).1.inner.control = .finished output)
    (info : Info) (metadata : NativeGoldPackedZeroPreflight.metadata shape = some info) (admitted : Admitted shape)
    (source : (Fin shape.numFactors.val ⊕ Unit) → ℕ → Fin shape.width.val → Goldilocks)
    (crossing : Crossing (fun term => arity shape term+1) (coefficient shape)
      (PackedZeroFirst.reducedIndices (arity shape) (factorIndex shape admitted)) shape.width.val
      (NativeGoldSingleZeroVerifier.execute shape proof fuel (NativeGoldSingleZeroVerifier.initial parent shape proof) world).1.inner.rounds source) :
    RootEvent world shape proof (NativeGoldSingleZeroVerifier.execute shape proof fuel (NativeGoldSingleZeroVerifier.initial parent shape proof) world).1.inner info admitted source := by
  obtain ⟨front,entry,back,ordered,before,after⟩ := crossing
  have found : (NativeGoldSingleZeroVerifier.execute shape proof fuel (NativeGoldSingleZeroVerifier.initial parent shape proof) world).1.inner.rounds[front.length]? = some entry := by
    rw [ordered]
    simp
  obtain ⟨otherInfo,otherMetadata,otherAdmitted,meaning,message,prior,next,facts,messageSize,recovery⟩ :=
    NativeGoldSingleRoundHealing.initialized (Suffix := MatrixFold.Cube back.length) parent shape proof fuel world output finished front.length entry found
  have sameInfo : otherInfo = info := Option.some.inj (otherMetadata.symm.trans metadata)
  subst otherInfo
  obtain ⟨_,_,_,otherFacts,_,_,_,_,paired,round,draw⟩ := meaning
  let sourceAt := tables shape.width.val (front.map CompletedRound.pair) source
  have falseClaim : fieldVector shape.width.val prior facts.priorSize ≠
      PackedSumcheckRound.claim (fun term => arity shape term+1) (coefficient shape)
        (PackedZeroFirst.reducedIndices (arity shape) (factorIndex shape admitted)) (roundTables shape.width.val back.length sourceAt) := by
    intro equal
    apply before
    rw [facts.before]
    apply (NativeGoldTailSource.truth_single _ _ _ _ _ _ _).mpr
    have value : fieldVector shape.width.val prior facts.priorSize =
        NativeGoldTailSource.sum (fun term => arity shape term+1) (coefficient shape)
          (PackedZeroFirst.reducedIndices (arity shape) (factorIndex shape admitted)) shape.width.val (back.length+1) sourceAt :=
      equal.trans (NativeGoldTailSource.sum_succ _ _ _ _ _ _).symm
    exact (NativeGoldSingleRoundMeaning.fieldVector_rebuild _ _ _).symm.trans (congrArg List.ofFn value)
  have afterValue : next.map goldValue = List.ofFn
      (NativeGoldTailSource.sum (fun term => arity shape term+1) (coefficient shape)
        (PackedZeroFirst.reducedIndices (arity shape) (factorIndex shape admitted)) shape.width.val back.length
        (fun factor => step shape.width.val entry.pair (sourceAt factor))) := by
    apply (NativeGoldTailSource.truth_single _ _ _ _ _ _ _).mp
    rw [←facts.after]
    exact after
  have healed : fieldVector shape.width.val next facts.nextSize =
      fun lane => (PackedSumcheckRound.polynomial (nodes shape admitted) (fun term => arity shape term+1) (coefficient shape)
        (PackedZeroFirst.reducedIndices (arity shape) (factorIndex shape admitted)) (roundTables shape.width.val back.length sourceAt)).eval
          (fieldVector shape.width.val entry.challenges facts.sampleSize lane) := by
    apply List.ofFn_injective
    exact (NativeGoldSingleRoundMeaning.fieldVector_rebuild _ _ _).trans
      (afterValue.trans (congrArg List.ofFn (NativeGoldTailSource.sum_step _ _ _ _ _ _ entry.pair (nodes shape admitted) _ paired)))
  obtain ⟨_,nonzero,degree,card,roots⟩ := recovery (roundTables shape.width.val back.length sourceAt) falseClaim
  exact ⟨front,entry,back,ordered,round.ordinal,message,prior,next,facts,messageSize,draw,nonzero,degree,card,roots (fun lane => congrFun healed lane)⟩

theorem initialized (parent : Transcript) (shape : Shape) (proof : Instance) (fuel : ℕ) (world : World) (output : List Subclaim)
    (finished : (NativeGoldSingleZeroVerifier.execute shape proof fuel (NativeGoldSingleZeroVerifier.initial parent shape proof) world).1.inner.control = .finished output) :
    let machine := (NativeGoldSingleZeroVerifier.execute shape proof fuel (NativeGoldSingleZeroVerifier.initial parent shape proof) world).1.inner
    ∃ info, NativeGoldPackedZeroPreflight.metadata shape = some info ∧ ∃ admitted : Admitted shape,
      ∃ draw first claim points, ∃ _facts : NativeGoldSingleFirstData.Facts world shape proof machine draw first claim points,
        ∀ source : (Fin shape.numFactors.val ⊕ Unit) → ℕ → Fin shape.width.val → Goldilocks,
          ¬Truth (fun term => arity shape term+1) (coefficient shape) (PackedZeroFirst.reducedIndices (arity shape) (factorIndex shape admitted))
            shape.width.val machine.rounds.length source [claim] →
          Truth (fun term => arity shape term+1) (coefficient shape) (PackedZeroFirst.reducedIndices (arity shape) (factorIndex shape admitted))
            shape.width.val 0 (tables shape.width.val (machine.rounds.map CompletedRound.pair) source) machine.state.expected →
          RootEvent world shape proof machine info admitted source := by
  obtain ⟨info,metadata,admitted,draw,first,claim,points,facts,cross⟩ :=
    NativeGoldSingleTailCrossing.initialized parent shape proof fuel world output finished
  refine ⟨info,metadata,admitted,draw,first,claim,points,facts,?_⟩
  intro source wrong terminal
  exact recover parent shape proof fuel world output finished info metadata admitted source (cross source wrong terminal)

end
end FormalProof4FHE.HasteBoots.NativeGoldSingleTailRecovery
