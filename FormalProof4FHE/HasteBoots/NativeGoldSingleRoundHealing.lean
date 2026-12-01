module
public import FormalProof4FHE.HasteBoots.NativeGoldSingleRoundMeaning
@[expose] public section

/-! Deterministic healing witness for an actual initialized native round.
A false incoming claim makes the sent polynomial differ from the honest
finite-table polynomial. If all actual output lanes heal, their actual
challenges are roots of that same nonzero bounded-degree difference.
This statement imposes no uniform law on adaptive transcript challenges. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldSingleRoundHealing
open NativeGoldPackedShape (Shape Admitted)
open NativeGoldPackedZeroWire (Instance Row)
open NativeGoldPackedZeroVerifier (CompletedRound Subclaim)
open NativeGoldPackedZeroPreflight (Info)
open NativeGoldSingleZeroVerifier (execute initial)
open NativeGoldSingleRoundData (Facts)
open NativeFieldRepresentation (GoldWord goldValue)
open NativeFields (Goldilocks)
open NativeGoldPackedTerminalMeaning (fieldVector)
open NativeGoldPackedPolynomialSchema (nodes)
open NativeGoldPackedExpressionMeaning (arity coefficient factorIndex)
open NativeTranscript (Transcript)
open InputIndexedOracle (World)

def Recovery {Suffix : Type} [Fintype Suffix] (shape : Shape) (proof : Instance) (position : ℕ) (entry : CompletedRound)
    (info : Info) (admitted : Admitted shape) (message : Row) (prior next : List GoldWord)
    (facts : Facts shape proof position entry message prior next) (messageSize : message.val.length = info.tailDegree+1) : Prop :=
  ∀ tables : (Fin shape.numFactors.val ⊕ Unit) → Bool → Suffix → Fin shape.width.val → Goldilocks,
    let sent := NativeGoldBaseInterpolation.polynomial info.tailDegree message.val messageSize
    let honest := PackedSumcheckRound.polynomial (nodes shape admitted) (fun term => arity shape term+1)
      (coefficient shape) (PackedZeroFirst.reducedIndices (arity shape) (factorIndex shape admitted)) tables
    let correct := PackedSumcheckRound.claim (fun term => arity shape term+1)
      (coefficient shape) (PackedZeroFirst.reducedIndices (arity shape) (factorIndex shape admitted)) tables
    let challenge := fieldVector shape.width.val entry.challenges facts.sampleSize
    fieldVector shape.width.val prior facts.priorSize ≠ correct →
      sent ≠ honest ∧ sent-honest ≠ 0 ∧ (sent-honest).natDegree ≤ info.tailDegree ∧
        (Finset.univ.filter (fun point : Goldilocks => sent.eval point = honest.eval point)).card ≤ info.tailDegree ∧
        ((∀ lane, fieldVector shape.width.val next facts.nextSize lane = honest.eval (challenge lane)) →
          ∀ lane, (sent-honest).eval (challenge lane) = 0)

private theorem recovery_of_round {Suffix : Type} [Fintype Suffix]
    (shape : Shape) (proof : Instance) (position : ℕ) (entry : CompletedRound) (info : Info)
    (metadata : NativeGoldPackedZeroPreflight.metadata shape = some info) (admitted : Admitted shape)
    (message : Row) (prior next : List GoldWord) (facts : Facts shape proof position entry message prior next)
    (messageSize : message.val.length = info.tailDegree+1)
    (degree : (NativeGoldBaseInterpolation.polynomial info.tailDegree message.val messageSize).natDegree ≤ info.tailDegree)
    (checked : PackedSumcheckProbability.Checks (nodes shape admitted) (fieldVector shape.width.val prior facts.priorSize)
      (NativeGoldBaseInterpolation.polynomial info.tailDegree message.val messageSize))
    (updated : next.map goldValue = List.ofFn (fun lane =>
      (NativeGoldBaseInterpolation.polynomial info.tailDegree message.val messageSize).eval
        (fieldVector shape.width.val entry.challenges facts.sampleSize lane))) :
    Recovery (Suffix := Suffix) shape proof position entry info admitted message prior next facts messageSize := by
  intro tables
  dsimp only
  intro falseClaim
  have actual := NativeGoldPackedZeroPreflight.metadata_spec shape info metadata
  have schema := NativeGoldPackedPolynomialSchema.metadata_schema shape info metadata
  have honestDegree := (NativeGoldPackedPolynomialSchema.tail_degree shape info.reduced admitted actual.2.2.1 tables).trans
    (le_of_eq schema.2.2.2.1.symm)
  have truthful := PackedSumcheckRound.polynomial_check (nodes shape admitted) (fun term => arity shape term+1)
    (coefficient shape) (PackedZeroFirst.reducedIndices (arity shape) (factorIndex shape admitted)) tables
  have different := PackedSumcheckProbability.checked_distinct _ _ _ _ _ falseClaim checked truthful
  refine ⟨different,sub_ne_zero.mpr different,
    (Polynomial.natDegree_sub_le _ _).trans (max_le degree honestDegree),
    PackedSumcheckProbability.agreement_card _ _ info.tailDegree different degree honestDegree,?_⟩
  intro healed lane
  have output : fieldVector shape.width.val next facts.nextSize = fun lane =>
      (NativeGoldBaseInterpolation.polynomial info.tailDegree message.val messageSize).eval
        (fieldVector shape.width.val entry.challenges facts.sampleSize lane) := by
    apply List.ofFn_injective
    exact (NativeGoldSingleRoundMeaning.fieldVector_rebuild _ _ _).trans updated
  rw [Polynomial.eval_sub,←congrFun output lane,healed lane,sub_self]

theorem initialized {Suffix : Type} [Fintype Suffix]
    (parent : Transcript) (shape : Shape) (proof : Instance) (fuel : ℕ) (world : World) (output : List Subclaim)
    (finished : (execute shape proof fuel (initial parent shape proof) world).1.inner.control = .finished output)
    (position : ℕ) (entry : CompletedRound)
    (found : (execute shape proof fuel (initial parent shape proof) world).1.inner.rounds[position]? = some entry) :
    ∃ info, NativeGoldPackedZeroPreflight.metadata shape = some info ∧
      ∃ admitted : Admitted shape, NativeGoldSingleRoundMeaning.Contract world shape proof position entry info admitted ∧
        ∃ message prior next, ∃ facts : Facts shape proof position entry message prior next,
          ∃ messageSize : message.val.length = info.tailDegree+1,
            Recovery (Suffix := Suffix) shape proof position entry info admitted message prior next facts messageSize := by
  obtain ⟨info,metadata,admitted,contract⟩ :=
    NativeGoldSingleRoundMeaning.initialized parent shape proof fuel world output finished position entry found
  refine ⟨info,metadata,admitted,contract,?_⟩
  obtain ⟨message,prior,next,facts,messageSize,degree,checked,updated,_⟩ := contract
  exact ⟨message,prior,next,facts,messageSize,
    recovery_of_round shape proof position entry info metadata admitted message prior next facts messageSize degree checked updated⟩

end FormalProof4FHE.HasteBoots.NativeGoldSingleRoundHealing
