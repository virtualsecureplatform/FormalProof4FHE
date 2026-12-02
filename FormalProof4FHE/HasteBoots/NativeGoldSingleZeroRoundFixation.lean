module
public import FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFirstFixation
public import FormalProof4FHE.HasteBoots.NativeGoldSingleTailRecovery
public import FormalProof4FHE.HasteBoots.NativeGoldSingleFirstTailSource
import all Init.Data.String.Defs
@[expose] public section

/-! What is fixed at the first positive read of a tail-round stream of a
finished single native ZeroCheck. The stream input ends with the frame of the
sent round message followed by the vector header, so equal inputs carry equal
round messages. The equality draw is the first recorded draw and the draw of
tail round `j` is recorded at index `j+2`, so the equality coefficients are
fixed on the receipt-completed fibre up to the whole-program receipt events.
The request extends the parent by frames that avoid every marker the verifier
never writes. The root event of the actual round draw is an event of the
canonical collector on the request input. The sent-minus-honest round
polynomial is a function of the message, the earlier pairs, the number of
remaining rounds and the reduced source only; the reduced source is a function
of the first pair, the equality points, the mixing words and the original
source only. Every sent round message has length at most
`(2*width-1)*(maxArity+1)+1`.

Claimed: these deterministic facts for one or two finished runs. Not claimed:
any probability bound. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldSingleZeroRoundFixation
open NativeGoldSingleZeroVerifier (execute initial certificate)
open NativeGoldSingleZeroFirstFixation (header encodeMany_append pending_input header_valid)
open NativeGoldPackedShape (Shape Admitted maxArity)
open NativeGoldPackedZeroWire (Instance Row)
open NativeGoldPackedZeroVerifier (Draw Subclaim Request CompletedRound)
open NativeGoldPackedZeroFieldInvariant (fieldPhase)
open NativeGoldSingleZeroFrameBounds (Small)
open NativeGoldPackedExpressionMeaning (arity coefficient factorIndex)
open NativeGoldPackedPolynomialSchema (nodes)
open NativeGoldPackedTerminalMeaning (fieldVector)
open NativeGoldPackedFirstReduction (mixingValue)
open NativeGoldTailSource (tables roundTables)
open NativeGoldCoefficientsQuery (Pair)
open NativeGoldVectorEventLaw (Collected)
open NativeFieldRepresentation (GoldWord)
open NativeTranscript (Transcript utf8)
open NativeTranscriptFraming (Framed AvoidingExtension)
open TranscriptFrame (Frame encodeMany)
open NativeFields (Goldilocks goldilocksModulus)
open InputIndexedOracle (World)
open OracleProgram (Program run runPrefix)
noncomputable section

/-- The frame binding one sent round message. -/
def roundFrame (message : Row) : Frame :=
  ⟨1,utf8 "packed round",NativeLookupRequestWire.rowCodec.encode message⟩

/-- A tail-round request input is a valid frame list ending with the frame of
the head message of its packet and the vector header. -/
theorem round_draw_frames (parent : Transcript) (shape : Shape) (proof : Instance) (fuel : ℕ) (world : World)
    (small : Small shape) (framed : Framed parent) (draw : Draw)
    (member : draw ∈ (execute shape proof fuel (initial parent shape proof) world).1.inner.draws)
    (width : ℕ) (packet : NativeGoldPackedZeroWire.RoundPacket) (purpose : draw.request.purpose = .round width packet) :
    ∃ (before : List Frame) (message : Row), (∀ frame ∈ before, TranscriptFrame.Valid frame) ∧
      packet.messages.val.head? = some message ∧
      (fieldPhase draw.request).pending.input = encodeMany (before ++ roundFrame message :: header draw.request) ∧
      draw.request.label = utf8 "packed independent challenges" := by
  obtain ⟨tick,message,head,beforeAt,label⟩ :=
    NativeGoldSingleZeroDrawLayout.round_request parent shape proof fuel world draw member width packet purpose
  obtain ⟨frames,bytes,valid⟩ := NativeTranscriptFraming.of_extension framed
    (NativeGoldSingleZeroTranscriptExtension.execute_extension parent shape proof tick world small)
  refine ⟨frames,message,valid,head,?_,label⟩
  rw [pending_input,beforeAt]
  change ((execute shape proof tick (initial parent shape proof) world).1.inner.state.transcript.input ++
    TranscriptFrame.encode (roundFrame message)) ++ encodeMany (header draw.request) = _
  rw [bytes,encodeMany_append]
  simp only [TranscriptFrame.encodeMany,List.append_assoc]

/-- Equal tail-round request inputs of two runs carry equal round messages. -/
theorem round_message_eq (parent otherParent : Transcript) (shape otherShape : Shape) (proof otherProof : Instance)
    (fuel otherFuel : ℕ) (world other : World) (small : Small shape) (otherSmall : Small otherShape)
    (framed : Framed parent) (otherFramed : Framed otherParent) (draw otherDraw : Draw)
    (member : draw ∈ (execute shape proof fuel (initial parent shape proof) world).1.inner.draws)
    (otherMember : otherDraw ∈ (execute otherShape otherProof otherFuel (initial otherParent otherShape otherProof) other).1.inner.draws)
    (width otherWidth : ℕ) (packet otherPacket : NativeGoldPackedZeroWire.RoundPacket)
    (purpose : draw.request.purpose = .round width packet)
    (otherPurpose : otherDraw.request.purpose = .round otherWidth otherPacket)
    (message otherMessage : Row) (head : packet.messages.val.head? = some message)
    (otherHead : otherPacket.messages.val.head? = some otherMessage)
    (size : message.val.length ≤ 7176) (otherSize : otherMessage.val.length ≤ 7176)
    (same : (fieldPhase draw.request).pending.input = (fieldPhase otherDraw.request).pending.input) :
    message = otherMessage := by
  obtain ⟨left,leftMessage,leftValid,leftHead,leftBytes,leftLabel⟩ :=
    round_draw_frames parent shape proof fuel world small framed draw member width packet purpose
  obtain ⟨right,rightMessage,rightValid,rightHead,rightBytes,rightLabel⟩ :=
    round_draw_frames otherParent otherShape otherProof otherFuel other otherSmall otherFramed otherDraw otherMember
      otherWidth otherPacket otherPurpose
  cases Option.some.inj (leftHead.symm.trans head)
  cases Option.some.inj (rightHead.symm.trans otherHead)
  have labelFits : (utf8 "packed independent challenges").length < TranscriptFrame.lengthLimit := by decide +kernel
  have roundValid (row : Row) (fits : row.val.length ≤ 7176) : TranscriptFrame.Valid (roundFrame row) :=
    ⟨by change (utf8 "packed round").length < TranscriptFrame.lengthLimit; decide +kernel,
      NativeGoldSingleZeroFrameBounds.row_fits row fits⟩
  have allValid (frames : List Frame) (valid : ∀ frame ∈ frames, TranscriptFrame.Valid frame) (row : Row)
      (rowFits : TranscriptFrame.Valid (roundFrame row)) (request : Request)
      (fits : request.label.length < TranscriptFrame.lengthLimit) :
      ∀ frame ∈ frames ++ roundFrame row :: header request, TranscriptFrame.Valid frame := by
    intro frame inside
    rcases List.mem_append.mp inside with old | added
    · exact valid frame old
    · rcases List.mem_cons.mp added with rfl | tail
      · exact rowFits
      · exact header_valid request fits frame tail
  have lists := TranscriptFrame.encodeMany_injective _ _
    (allValid left leftValid message (roundValid message size) draw.request (by rw [leftLabel]; exact labelFits))
    (allValid right rightValid otherMessage (roundValid otherMessage otherSize) otherDraw.request
      (by rw [rightLabel]; exact labelFits))
    (leftBytes.symm.trans (same.trans rightBytes))
  have tails := (List.append_inj' lists (by simp only [header,List.length_cons,List.length_nil])).2
  have frames := (List.cons.inj tails).1
  exact NativeLookupRequestWire.rowCodec.encode_injective (congrArg Frame.message frames)

/-- The draw of tail round `position` of a finished run is recorded at index
`position+2`. -/
theorem round_at (parent : Transcript) (shape : Shape) (proof : Instance) (fuel : ℕ) (world : World)
    (output : List Subclaim)
    (finished : (execute shape proof fuel (initial parent shape proof) world).1.inner.control = .finished output)
    (position : ℕ) (entry : CompletedRound)
    (found : (execute shape proof fuel (initial parent shape proof) world).1.inner.rounds[position]? = some entry) :
    (execute shape proof fuel (initial parent shape proof) world).1.inner.draws[position+2]? = some entry.draw := by
  obtain ⟨equality,first,layout,_⟩ :=
    NativeGoldSingleZeroDrawLayout.finished_layout parent shape proof fuel world output finished
  rw [layout]
  simp only [List.getElem?_cons_succ,List.getElem?_map,found,Option.map_some]

/-- The equality coefficients are fixed on the receipt-completed fibre of the
first read of a tail-round stream, up to the receipt collision event. -/
theorem equality_on_tail_fiber {A : Type} (program : Program A) (parent otherParent : Transcript) (shape otherShape : Shape)
    (proof otherProof : Instance) (fuel otherFuel : ℕ) (world other : World)
    (small : Small shape) (otherSmall : Small otherShape)
    (framed : Framed parent) (otherFramed : Framed otherParent)
    (history : (execute shape proof fuel (initial parent shape proof) world).2.Sublist (run program world).run.2)
    (otherHistory : (execute otherShape otherProof otherFuel (initial otherParent otherShape otherProof) other).2.Sublist
      (run program other).run.2)
    (output otherOutput : List Subclaim)
    (finished : (execute shape proof fuel (initial parent shape proof) world).1.inner.control = .finished output)
    (otherFinished : (execute otherShape otherProof otherFuel (initial otherParent otherShape otherProof) other).1.inner.control =
      .finished otherOutput)
    (equality otherEquality : Draw)
    (equalityMember : equality ∈ (execute shape proof fuel (initial parent shape proof) world).1.inner.draws)
    (otherEqualityMember : otherEquality ∈
      (execute otherShape otherProof otherFuel (initial otherParent otherShape otherProof) other).1.inner.draws)
    {index otherIndex : NativeUsizeMessage.Usize} {vars otherVars equalityWidth otherEqualityWidth : ℕ}
    (equalityPurpose : equality.request.purpose = .equality index equalityWidth vars)
    (otherEqualityPurpose : otherEquality.request.purpose = .equality otherIndex otherEqualityWidth otherVars)
    (position : ℕ) (entry otherEntry : CompletedRound)
    (found : (execute shape proof fuel (initial parent shape proof) world).1.inner.rounds[position]? = some entry)
    (otherFound : (execute otherShape otherProof otherFuel (initial otherParent otherShape otherProof) other).1.inner.rounds[position]? =
      some otherEntry)
    (same : (fieldPhase entry.draw.request).pending.input = (fieldPhase otherEntry.draw.request).pending.input)
    (first : ProgramFirstStreamRead.First program world (fieldPhase entry.draw.request).pending.input)
    (fiber : (ReceiptCandidateCompletion.extend (fun candidate => runPrefix first.position program candidate) other).run =
      (ReceiptCandidateCompletion.extend (fun candidate => runPrefix first.position program candidate) world).run)
    (safe : ¬ ProgramReceiptCoverage.Bad program world) (otherSafe : ¬ ProgramReceiptCoverage.Bad program other) :
    otherEquality.coefficients.values = equality.coefficients.values ∨ ProgramReceiptCollision.Bad program world :=
  NativeGoldSingleZeroReturned.indexed_draw_values_on_fiber program parent otherParent shape otherShape proof otherProof
    fuel otherFuel world other small otherSmall framed otherFramed history otherHistory 0 (position+2) 0 (position+2)
    equality otherEquality entry.draw otherEntry.draw (by omega) (by omega)
    (NativeGoldSingleZeroFirstFixation.equality_at parent shape proof fuel world output finished equality equalityMember
      index equalityWidth vars equalityPurpose)
    (round_at parent shape proof fuel world output finished position entry found)
    (NativeGoldSingleZeroFirstFixation.equality_at otherParent otherShape otherProof otherFuel other otherOutput otherFinished
      otherEquality otherEqualityMember otherIndex otherEqualityWidth otherVars otherEqualityPurpose)
    (round_at otherParent otherShape otherProof otherFuel other otherOutput otherFinished position otherEntry otherFound)
    rfl same first fiber safe otherSafe

/-- A tail-round request extends the parent by frames avoiding every marker
the single verifier never writes. -/
theorem round_draw_avoiding (parent : Transcript) (shape : Shape) (proof : Instance) (fuel : ℕ) (world : World)
    (small : Small shape) (draw : Draw)
    (member : draw ∈ (execute shape proof fuel (initial parent shape proof) world).1.inner.draws)
    (width : ℕ) (packet : NativeGoldPackedZeroWire.RoundPacket) (purpose : draw.request.purpose = .round width packet)
    (message : Row) (head : packet.messages.val.head? = some message) (size : message.val.length ≤ 7176)
    (marker : Frame) (safe : NativeGoldSingleZeroMarkerExtension.Marker marker) :
    AvoidingExtension marker parent (fieldPhase draw.request).pending := by
  obtain ⟨tick,sent,sentHead,beforeAt,label⟩ :=
    NativeGoldSingleZeroDrawLayout.round_request parent shape proof fuel world draw member width packet purpose
  cases Option.some.inj (sentHead.symm.trans head)
  have reached := NativeGoldSingleZeroMarkerExtension.execute_avoiding parent shape proof tick world small marker safe
  have bound : AvoidingExtension marker (execute shape proof tick (initial parent shape proof) world).1.inner.state.transcript
      (NativeGoldSingleZeroWire.bindRound (execute shape proof tick (initial parent shape proof) world).1.inner.state.transcript
        message) :=
    AvoidingExtension.absorb marker _ (roundFrame message)
      ⟨by change (utf8 "packed round").length < TranscriptFrame.lengthLimit; decide +kernel,
        NativeGoldSingleZeroFrameBounds.row_fits message size⟩
      (fun equal => safe.2 _ (by simp [roundFrame]) (congrArg (·.label) equal))
  change AvoidingExtension marker parent
    (NativePrimeRequest.phase goldilocksModulus draw.request.before .vector draw.request.label draw.request.count).pending
  rw [beforeAt,label]
  have typed : AvoidingExtension marker
      (NativeGoldSingleZeroWire.bindRound (execute shape proof tick (initial parent shape proof) world).1.inner.state.transcript message)
      (TypedFieldRequest.prepare (NativeGoldSingleZeroWire.bindRound
        (execute shape proof tick (initial parent shape proof) world).1.inner.state.transcript message) .vector) :=
    AvoidingExtension.absorb marker _ ⟨1,utf8 "typed request kind",TypedFieldRequest.kindBytes .vector⟩
      (by unfold TranscriptFrame.Valid; decide +kernel)
      (fun equal => safe.2 _ (by simp) (congrArg (·.label) equal))
  have prime : AvoidingExtension marker
      (TypedFieldRequest.prepare (NativeGoldSingleZeroWire.bindRound
        (execute shape proof tick (initial parent shape proof) world).1.inner.state.transcript message) .vector)
      (NativePrimeRequest.prepare (NativeGoldSingleZeroWire.bindRound
        (execute shape proof tick (initial parent shape proof) world).1.inner.state.transcript message) .vector) :=
    AvoidingExtension.absorb marker _ ⟨1,utf8 "field challenge kind",utf8 "prime vector"⟩
      (by unfold TranscriptFrame.Valid; decide +kernel)
      (fun equal => safe.2 _ (by simp) (congrArg (·.label) equal))
  exact reached.trans (bound.trans (typed.trans (prime.trans
    (AvoidingExtension.beginField marker _ (utf8 "packed independent challenges") goldilocksModulus draw.request.count.val
      (by decide +kernel) (by rw [safe.1]; decide)))))

/-- All lane challenges of a completed round being roots of a polynomial is an
event of the canonical collector on the round request input. -/
theorem root_collected (world : World) (width : ℕ) (proof : NativeGoldPackedZeroWire.Proof) (index : ℕ)
    (entry : CompletedRound) (round : NativeGoldPackedZeroProgress.RoundValid proof width index entry)
    (valid : NativeGoldPackedZeroFieldInvariant.DrawValid world entry.draw)
    (size : entry.challenges.length = width) (difference : Polynomial Goldilocks)
    (roots : ∀ lane, difference.eval (fieldVector width entry.challenges size lane) = 0) :
    Collected width (fun values => ∀ lane, difference.eval (values lane) = 0)
      (fieldPhase entry.draw.request).pending.input world := by
  obtain ⟨budget,values⟩ := NativeGoldPackedZeroFieldInvariant.draw_values valid
  have atCount (count : ℕ) (equal : entry.draw.request.count.val = count) :
      NativeFieldVectorLaw.values goldilocksModulus budget count (fieldPhase entry.draw.request) world =
        some (fun row : Fin count => (entry.draw.coefficients.values[row.val]?.getD 0 : Goldilocks)) := by
    cases equal
    exact values
  have total : entry.draw.coefficients.values.length = width := by
    have mapped := congrArg List.length round.values
    rw [List.length_map,size] at mapped
    exact mapped.symm
  apply NativeGoldVectorEventLaw.collected_of_phase _ _ (fieldPhase entry.draw.request) world rfl
  refine ⟨budget,?_⟩
  rw [atCount _ round.count]
  intro lane
  have inside : lane.val < entry.draw.coefficients.values.length := by rw [total]; exact lane.isLt
  have canonical := valid.1.2.1 _ (List.getElem_mem inside)
  have word : entry.challenges[lane.val]? = some (NativePrimeRequest.goldWord entry.draw.coefficients.values[lane.val]) := by
    rw [round.values,List.getElem?_map,List.getElem?_eq_getElem inside]
    rfl
  obtain ⟨_,located⟩ := List.getElem?_eq_some_iff.mp word
  have value : fieldVector width entry.challenges size lane =
      (entry.draw.coefficients.values[lane.val]?.getD 0 : Goldilocks) := by
    change NativeFieldRepresentation.goldValue (entry.challenges[lane.val]'_) = _
    rw [located]
    simp only [List.getElem?_eq_getElem inside,Option.getD_some,NativeFieldRepresentation.goldValue,
      NativePrimeRequest.goldWord_exact _ canonical]
  change difference.eval (entry.draw.coefficients.values[lane.val]?.getD 0 : Goldilocks) = 0
  rw [← value]
  exact roots lane

/-- Sent round polynomial minus the honest round polynomial of a source folded
by the earlier pairs, with `remaining` rounds after the current one. -/
def difference (shape : Shape) (degree : ℕ) (message : Row) (messageSize : message.val.length = degree+1)
    (admitted : Admitted shape) (pairs : List Pair) (remaining : ℕ)
    (source : (Fin shape.numFactors.val ⊕ Unit) → ℕ → Fin shape.width.val → Goldilocks) : Polynomial Goldilocks :=
  NativeGoldBaseInterpolation.polynomial degree message.val messageSize -
    PackedSumcheckRound.polynomial (nodes shape admitted) (fun term => arity shape term+1) (coefficient shape)
      (PackedZeroFirst.reducedIndices (arity shape) (factorIndex shape admitted))
      (roundTables shape.width.val remaining (tables shape.width.val pairs source))

theorem difference_congr (shape : Shape) {degree otherDegree : ℕ} {message otherMessage : Row}
    (messageSize : message.val.length = degree+1) (otherMessageSize : otherMessage.val.length = otherDegree+1)
    (admitted otherAdmitted : Admitted shape) {pairs otherPairs : List Pair} {remaining otherRemaining : ℕ}
    {source otherSource : (Fin shape.numFactors.val ⊕ Unit) → ℕ → Fin shape.width.val → Goldilocks}
    (sameDegree : degree = otherDegree) (sameMessage : message = otherMessage) (samePairs : pairs = otherPairs)
    (sameRemaining : remaining = otherRemaining) (sameSource : source = otherSource) :
    difference shape degree message messageSize admitted pairs remaining source =
      difference shape otherDegree otherMessage otherMessageSize otherAdmitted otherPairs otherRemaining otherSource := by
  subst sameDegree sameMessage samePairs sameRemaining sameSource
  rfl

theorem mixingValue_congr (width : ℕ) {mixing otherMixing : List GoldWord} (size : mixing.length = width*width)
    (otherSize : otherMixing.length = width*width) (same : mixing = otherMixing) :
    mixingValue width mixing size = mixingValue width otherMixing otherSize := by
  subst same
  rfl

/-- The reduced tail source depends only on the first pair, the equality
points, the mixing words and the original source. -/
theorem reduced_congr (world other : World) (shape : Shape) (proof otherProof : Instance)
    (machine otherMachine : NativeGoldPackedZeroVerifier.Machine) (draw otherDraw : Draw) {first otherFirst : Pair}
    (claim otherClaim : List GoldWord) {points otherPoints : List (List GoldWord)}
    (facts : NativeGoldSingleFirstData.Facts world shape proof machine draw first claim points)
    (otherFacts : NativeGoldSingleFirstData.Facts other shape otherProof otherMachine otherDraw otherFirst otherClaim otherPoints)
    {source otherSource : Fin shape.numFactors.val → ℕ → Fin shape.width.val → Goldilocks}
    (sameFirst : first = otherFirst) (samePoints : points = otherPoints)
    (sameMixing : machine.state.mixing = otherMachine.state.mixing) (sameSource : source = otherSource) :
    NativeGoldSingleFirstTailSource.reduced world shape proof machine draw first claim points facts source =
      NativeGoldSingleFirstTailSource.reduced other shape otherProof otherMachine otherDraw otherFirst otherClaim otherPoints
        otherFacts otherSource := by
  subst sameFirst samePoints sameSource
  unfold NativeGoldSingleFirstTailSource.reduced
  rw [mixingValue_congr shape.width.val facts.mixingSize otherFacts.mixingSize sameMixing]

/-- Adding the public equality factor raises the maximal arity by at most one. -/
theorem reduced_arity (shape reduced : Shape) (budget : ℕ) (bound : maxArity shape ≤ budget)
    (computed : NativeGoldPackedZeroPreflight.reducedShape shape = some reduced) : maxArity reduced ≤ budget+1 := by
  have original := NativeGoldPackedZeroPreflight.reduced_spec shape reduced computed
  have bounded (terms : List NativeGoldPackedShape.Term) (bounds : ∀ term ∈ terms, term.2.val.length ≤ budget+1) :
      terms.foldr (fun term rest => max term.2.val.length rest) 0 ≤ budget+1 := by
    induction terms with
    | nil => exact Nat.zero_le _
    | cons head tail ih =>
      exact max_le (bounds head List.mem_cons_self) (ih (fun term member => bounds term (List.mem_cons_of_mem head member)))
  apply bounded reduced.terms.val
  intro term member
  have mapped : (term.1,term.2.val) ∈ reduced.terms.val.map (fun value => (value.1,value.2.val)) :=
    List.mem_map.mpr ⟨term,member,rfl⟩
  rw [original.2.2.2] at mapped
  obtain ⟨old,inside,same⟩ := List.mem_map.mp mapped
  have indices := congrArg Prod.snd same
  have small := (NativeGoldPackedShape.arity_le shape old inside).trans bound
  have size := congrArg List.length indices
  simp only [List.length_append,List.length_singleton] at size
  omega

/-- Every sent tail-round message of a finished run has length at most
`(2*width-1)*(budget+1)+1` when the maximal arity is at most `budget`. -/
theorem message_length_le (parent : Transcript) (shape : Shape) (proof : Instance) (fuel : ℕ) (world : World)
    (output : List Subclaim)
    (finished : (execute shape proof fuel (initial parent shape proof) world).1.inner.control = .finished output)
    (position : ℕ) (entry : CompletedRound) (message : Row) (prior next : List GoldWord)
    (facts : NativeGoldSingleRoundData.Facts shape proof position entry message prior next)
    (budget : ℕ) (bound : maxArity shape ≤ budget) :
    message.val.length ≤ (2*shape.width.val-1)*(budget+1)+1 := by
  obtain ⟨info,metadata,_,widths⟩ := NativeGoldSingleTailGuards.guards parent shape proof fuel world output finished
  have actual := NativeGoldPackedZeroPreflight.metadata_spec shape info metadata
  have reducedWidth := (NativeGoldPackedZeroPreflight.reduced_spec shape info.reduced actual.2.2.1).2.1
  have degree := ((NativeGoldPackedShape.validate_iff info.reduced info.tailDegree).mp actual.2.2.2).2
  have arityBound := reduced_arity shape info.reduced budget bound actual.2.2.1
  have messageSize := widths message (List.mem_of_getElem? facts.original)
  rw [messageSize,degree]
  change (2*info.reduced.width.val-1)*maxArity info.reduced+1 ≤ _
  rw [reducedWidth]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ arityBound) 1

end
end FormalProof4FHE.HasteBoots.NativeGoldSingleZeroRoundFixation
