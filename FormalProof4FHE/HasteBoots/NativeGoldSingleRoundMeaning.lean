module
public import FormalProof4FHE.HasteBoots.NativeGoldSingleRoundData
public import FormalProof4FHE.HasteBoots.NativeGoldSingleTailGuards
public import FormalProof4FHE.HasteBoots.NativeGoldPackedTerminalMeaning
public import FormalProof4FHE.HasteBoots.NativeGoldPackedPolynomialSchema
@[expose] public section

/-! Every actual completed single tail round has the polynomial recurrence,
interpolation update and challenge-pair meaning used by packed sumcheck.
Metadata, message shape, all getters and draw provenance come from the
initialized native execution, with no independent polynomial certificate. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldSingleRoundMeaning
open NativeGoldPackedShape (Shape Admitted)
open NativeGoldPackedZeroWire (Instance Row)
open NativeGoldPackedZeroVerifier (CompletedRound Subclaim)
open NativeGoldPackedZeroPreflight (Info)
open NativeGoldSingleZeroVerifier (execute initial certificate)
open NativeGoldSingleRoundData (Facts)
open NativeFieldRepresentation (GoldWord goldValue)
open NativeFields (Goldilocks goldilocksModulus)
open NativeGoldPackedTerminalMeaning (fieldVector)
open NativeGoldPackedPolynomialSchema (nodes)
open NativeTranscript (Transcript)
open InputIndexedOracle (World)

def wordVector (width : ℕ) (values : List GoldWord) (size : values.length = width) : Fin width → GoldWord :=
  fun lane => values[lane.val]'(by rw [size]; exact lane.isLt)

theorem wordVector_rebuild (width : ℕ) (values : List GoldWord) (size : values.length = width) :
    List.ofFn (wordVector width values size) = values := by
  apply List.ext_getElem (by simpa only [List.length_ofFn] using size.symm)
  intro position inside other
  simp only [List.getElem_ofFn,wordVector]

theorem fieldVector_rebuild (width : ℕ) (values : List GoldWord) (size : values.length = width) :
    List.ofFn (fieldVector width values size) = values.map goldValue := by
  change List.ofFn (goldValue ∘ wordVector width values size) = values.map goldValue
  rw [←List.map_ofFn,wordVector_rebuild]

def Contract (world : World) (shape : Shape) (proof : Instance) (position : ℕ) (entry : CompletedRound)
    (info : Info) (admitted : Admitted shape) : Prop :=
  ∃ message prior next, ∃ facts : Facts shape proof position entry message prior next,
    ∃ messageSize : message.val.length = info.tailDegree+1,
      let sent := NativeGoldBaseInterpolation.polynomial info.tailDegree message.val messageSize
      let challenge := fieldVector shape.width.val entry.challenges facts.sampleSize
      sent.natDegree ≤ info.tailDegree ∧
        PackedSumcheckProbability.Checks (nodes shape admitted) (fieldVector shape.width.val prior facts.priorSize) sent ∧
        next.map goldValue = List.ofFn (fun lane => sent.eval (challenge lane)) ∧
        NativeGoldPackedMeaning.pairValue shape.width.val entry.pair =
          PackedSumcheckRound.challengePair (nodes shape admitted) challenge ∧
        NativeGoldPackedZeroProgress.RoundValid (certificate proof) shape.width.val position entry ∧
        NativeGoldPackedZeroFieldInvariant.DrawValid world entry.draw

private theorem checks_width {left right : ℕ} (same : left = right)
    (leftSmall : 2*left ≤ goldilocksModulus) (rightSmall : 2*right ≤ goldilocksModulus)
    (prior : List GoldWord) (leftSize : prior.length = left) (rightSize : prior.length = right)
    (sent : Polynomial Goldilocks)
    (checked : PackedSumcheckProbability.Checks (NativePackedInterpolation.nodes goldilocksModulus leftSmall)
      (fieldVector left prior leftSize) sent) :
    PackedSumcheckProbability.Checks (NativePackedInterpolation.nodes goldilocksModulus rightSmall)
      (fieldVector right prior rightSize) sent := by
  cases same
  exact checked

theorem initialized (parent : Transcript) (shape : Shape) (proof : Instance) (fuel : ℕ) (world : World)
    (output : List Subclaim)
    (finished : (execute shape proof fuel (initial parent shape proof) world).1.inner.control = .finished output)
    (position : ℕ) (entry : CompletedRound)
    (found : (execute shape proof fuel (initial parent shape proof) world).1.inner.rounds[position]? = some entry) :
    ∃ info, NativeGoldPackedZeroPreflight.metadata shape = some info ∧
      ∃ admitted : Admitted shape, Contract world shape proof position entry info admitted := by
  obtain ⟨message,prior,next,facts⟩ := NativeGoldSingleRoundData.initialized parent shape proof fuel world output finished position entry found
  obtain ⟨info,metadata,_,widths⟩ := NativeGoldSingleTailGuards.guards parent shape proof fuel world output finished
  have actual := NativeGoldPackedZeroPreflight.metadata_spec shape info metadata
  have admitted := (NativeGoldPackedPolynomialSchema.metadata_schema shape info metadata).1
  have reducedWidth := (NativeGoldPackedZeroPreflight.reduced_spec shape info.reduced actual.2.2.1).2.1
  have messageSize := widths message (List.mem_of_getElem? facts.original)
  have small : info.tailDegree < goldilocksModulus := by
    have bound := (NativeGoldPackedShape.validated_degree info.reduced info.tailDegree actual.2.2.2).2.1
    omega
  obtain ⟨round,draw,_⟩ := NativeGoldSingleZeroReturned.completed_round parent shape proof fuel world output finished position entry found
  obtain ⟨fits,checked⟩ := facts.checked
  have priorWidth : prior.length = info.reduced.width.val := by rw [reducedWidth]; exact facts.priorSize
  have reducedCheck : NativeGoldPackedChecks.checkRound info.reduced.width.val message ⟨prior,fits⟩ = true := by
    simpa only [reducedWidth] using checked
  have recurrence := (NativeGoldPackedChecks.round_polynomial info.reduced info.tailDegree actual.2.2.2
    message ⟨prior,fits⟩ messageSize priorWidth).mp reducedCheck
  have transported := checks_width (congrArg (fun width : NativeUsizeMessage.Usize => width.val) reducedWidth)
    ((NativeGoldPackedShape.interpolation_capacity info.reduced info.tailDegree actual.2.2.2).trans
      (NativeGoldPackedShape.validated_degree info.reduced info.tailDegree actual.2.2.2).2.1.le)
    (NativeGoldPackedPolynomialSchema.node_capacity shape admitted) prior priorWidth facts.priorSize _ recurrence
  have update := NativeGoldPackedBatchUpdate.evaluate_value info.tailDegree message messageSize small
    (wordVector shape.width.val entry.challenges facts.sampleSize)
  rw [wordVector_rebuild,facts.evaluated,Option.map_some] at update
  have valid := NativeGoldPackedZeroDimensions.challenge_valid entry.challenges entry.pair round.pair
  rw [facts.sampleSize] at valid
  have squareFits := (NativeGoldMatrix.validate_iff entry.pair.zero shape.width.val).mp valid.1 |>.2.2.1
  have pair := NativeGoldPackedChallengeMeaning.semantic shape.width.val
    (wordVector shape.width.val entry.challenges facts.sampleSize) admitted.1 squareFits
    (NativeGoldPackedPolynomialSchema.node_capacity shape admitted) entry.pair
    (by rw [wordVector_rebuild]; exact round.pair)
  refine ⟨info,metadata,admitted,message,prior,next,facts,messageSize,
    NativeGoldBaseInterpolation.polynomial_degree _ _ _ small,?_,?_,?_,round,draw⟩
  · exact transported
  · exact Option.some.inj update
  · exact pair

end FormalProof4FHE.HasteBoots.NativeGoldSingleRoundMeaning
