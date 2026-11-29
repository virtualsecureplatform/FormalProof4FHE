module
public import FormalProof4FHE.HasteBoots.NativeGoldSingleZeroReturned
@[expose] public section

/-! Recover the actual special first draw, its matrix/point split and the
single initial claim from a successful initialized single execution. The
same claim starts the complete stored tail chain. Equality points remain
the original stored rows, including all empty rows for a zero-length tail. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldSingleFirstData
open NativeGoldPackedShape (Shape)
open NativeGoldPackedZeroWire (Instance)
open NativeGoldPackedZeroVerifier (Draw Subclaim)
open NativeGoldSingleZeroVerifier (execute initial certificate)
open NativeGoldCoefficientsQuery (Pair)
open NativeFieldRepresentation (GoldWord)
open NativeTranscript (Transcript)
open InputIndexedOracle (World)

structure Facts (world : World) (shape : Shape) (proof : Instance) (machine : NativeGoldPackedZeroVerifier.Machine)
    (draw : Draw) (first : Pair) (claim : List GoldWord) (points : List (List GoldWord)) : Prop where
  member : draw ∈ machine.draws
  purpose : draw.request.purpose = .first shape.width.val
  requested : draw.request.count.val = shape.width.val*shape.width.val+shape.width.val
  completed : NativeGoldPackedZeroFieldInvariant.DrawValid world draw
  mixing : machine.state.mixing = (draw.coefficients.values.map NativePrimeRequest.goldWord).take (shape.width.val*shape.width.val)
  mixingSize : machine.state.mixing.length = shape.width.val*shape.width.val
  pointSize : ((draw.coefficients.values.map NativePrimeRequest.goldWord).drop (shape.width.val*shape.width.val)).length = shape.width.val
  firstAt : machine.state.firstPair = some first
  paired : NativeGoldPackedChallengePair.challengePair
    ((draw.coefficients.values.map NativePrimeRequest.goldWord).drop (shape.width.val*shape.width.val)) = some first
  reduced : NativeGoldPackedFirstReduction.initial shape.width.val proof.first machine.state.mixing
    ((draw.coefficients.values.map NativePrimeRequest.goldWord).drop (shape.width.val*shape.width.val)) = some claim
  claimSize : claim.length = shape.width.val
  chain : NativeGoldPackedZeroProgress.Chain (certificate proof) shape.width.val 0 [claim] machine.rounds machine.state.expected
  tailSize : machine.state.tail.length = shape.numVariables.val-1
  equalities : machine.state.equalities = [points]
  equalityCount : points.length = shape.width.val
  equalityWidths : ∀ point ∈ points, point.length = shape.numVariables.val-1

theorem initialized (parent : Transcript) (shape : Shape) (proof : Instance) (fuel : ℕ) (world : World) (output : List Subclaim)
    (finished : (execute shape proof fuel (initial parent shape proof) world).1.inner.control = .finished output) :
    ∃ bound info, NativeGoldSingleZeroWire.begin parent shape proof = .ok (bound,info) ∧
      ∃ draw first claim points, Facts world shape proof (execute shape proof fuel (initial parent shape proof) world).1.inner draw first claim points := by
  obtain ⟨bound,info,begun,geometry,_,contract,_⟩ := NativeGoldSingleZeroReturned.returned parent shape proof fuel world output finished
  have firstShape : geometry.first = shape := Option.some.inj geometry.head.symm
  obtain ⟨draw,first,initialExpected,member,purpose,requested,mixing,firstAt,paired,reduced,chain⟩ := contract.progress.origin
  have purposeAt : draw.request.purpose = .first shape.width.val := by simpa only [firstShape] using purpose
  have requestedAt : draw.request.count.val = shape.width.val*shape.width.val+shape.width.val := by simpa only [firstShape] using requested
  have mixingAt : (execute shape proof fuel (initial parent shape proof) world).1.inner.state.mixing =
      (draw.coefficients.values.map NativePrimeRequest.goldWord).take (shape.width.val*shape.width.val) := by simpa only [firstShape] using mixing
  have firstRead : NativeGoldPackedFirstReduction.initialBatch shape.width.val (certificate proof)
      (execute shape proof fuel (initial parent shape proof) world).1.inner.state.mixing
      ((draw.coefficients.values.map NativePrimeRequest.goldWord).drop (shape.width.val*shape.width.val)) = some initialExpected := by
    simpa only [firstShape] using reduced
  have count : initialExpected.length = 1 := NativeGoldPackedFirstReduction.initialBatch_length _ _ _ _ _ firstRead
  obtain ⟨claim,claimAt⟩ := List.length_eq_one_iff.mp count
  have related := NativeGoldPackedFirstReduction.initialBatch_related _ _ _ _ _ firstRead
  rw [claimAt] at related
  have initialClaim : NativeGoldPackedFirstReduction.initial shape.width.val proof.first
      (execute shape proof fuel (initial parent shape proof) world).1.inner.state.mixing
      ((draw.coefficients.values.map NativePrimeRequest.goldWord).drop (shape.width.val*shape.width.val)) = some claim := by
    cases related with | cons head tail => exact head
  have drawValid := NativeGoldSingleZeroFieldInvariant.completed_draw world parent shape proof fuel draw member
  have pointSize : ((draw.coefficients.values.map NativePrimeRequest.goldWord).drop (shape.width.val*shape.width.val)).length = shape.width.val := by
    rw [List.length_drop,drawValid.2.1,requestedAt]
    omega
  have equalityCount : (execute shape proof fuel (initial parent shape proof) world).1.inner.state.equalities.length = 1 :=
    contract.progress.equalities.count.trans contract.progress.done
  obtain ⟨points,pointsAt⟩ := List.length_eq_one_iff.mp equalityCount
  have pointDimensions := contract.progress.equalities.widths points (by
    change points ∈ (execute shape proof fuel (initial parent shape proof) world).1.inner.state.equalities
    rw [pointsAt]
    exact List.mem_cons_self)
  have tailSize : (execute shape proof fuel (initial parent shape proof) world).1.inner.state.tail.length = shape.numVariables.val-1 := by
    have pairs := contract.progress.tail
    have rounds := contract.progress.round
    change (execute shape proof fuel (initial parent shape proof) world).1.inner.state.tail =
      (execute shape proof fuel (initial parent shape proof) world).1.inner.rounds.map NativeGoldPackedZeroVerifier.CompletedRound.pair at pairs
    change (execute shape proof fuel (initial parent shape proof) world).1.inner.state.round =
      (execute shape proof fuel (initial parent shape proof) world).1.inner.rounds.length at rounds
    rw [pairs,List.length_map,←rounds,contract.complete,firstShape]
  refine ⟨bound,info,begun,draw,first,claim,points,member,purposeAt,requestedAt,drawValid.1,mixingAt,?_,pointSize,firstAt,?_,initialClaim,
    NativeGoldPackedZeroDimensions.initial_dimensions _ _ _ _ _ initialClaim,?_,tailSize,pointsAt,?_,?_⟩
  · simpa only [firstShape] using contract.progress.mixing
  · simpa only [firstShape] using paired
  · simpa only [firstShape,claimAt] using chain
  · simpa only [firstShape] using pointDimensions.1
  · simpa only [firstShape] using pointDimensions.2

/-- The first reduction's matrix and mixing words are fixed by a matching
first-draw receipt on the replay fiber. -/
theorem first_pair_and_mixing_on_fiber {A : Type}
    {past : World → NativeTranscript.Execution A} (replay : ObservationReplay.Replayable past)
    (world other : World) {shape otherShape : Shape} {proof otherProof : Instance}
    {machine otherMachine : NativeGoldPackedZeroVerifier.Machine}
    (left right : Draw) {first otherFirst : Pair} {claim otherClaim : List GoldWord}
    {points otherPoints : List (List GoldWord)}
    (leftFacts : Facts world shape proof machine left first claim points)
    (rightFacts : Facts other otherShape otherProof otherMachine right otherFirst otherClaim otherPoints)
    (width : shape.width.val = otherShape.width.val)
    (leftNamed : left.coefficients.phase.consumed ∈ ReceiptPayloadView.payloads (past world).run.2)
    (rightNamed : right.coefficients.phase.consumed ∈ ReceiptPayloadView.payloads (past other).run.2)
    (same : (ReceiptCandidateCompletion.extend past other).run = (ReceiptCandidateCompletion.extend past world).run)
    (receipt : (NativeTranscript.receipt world left.coefficients.phase.consumed).run.1 =
      (NativeTranscript.receipt other right.coefficients.phase.consumed).run.1) :
    (first = otherFirst ∧ machine.state.mixing = otherMachine.state.mixing) ∨
      ReceiptDigestFixation.Collision (past world).run.2 world := by
  obtain equal | collision := NativeGoldSingleZeroReturned.draw_values_eq_or_receipt_collision
    replay world other left right leftFacts.completed rightFacts.completed leftNamed rightNamed same receipt
  · have paired := rightFacts.paired
    rw [equal, ← width] at paired
    refine Or.inl ⟨Option.some.inj (leftFacts.paired.symm.trans paired), ?_⟩
    rw [leftFacts.mixing, rightFacts.mixing, equal, width]
  · exact Or.inr collision

end FormalProof4FHE.HasteBoots.NativeGoldSingleFirstData
