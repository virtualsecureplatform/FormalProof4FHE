module
public import FormalProof4FHE.HasteBoots.NativeGoldSingleZeroDrawLayout
public import FormalProof4FHE.HasteBoots.NativeGoldSingleZeroMarkerExtension
public import FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityData
public import FormalProof4FHE.HasteBoots.NativeGoldSingleFirstData
public import FormalProof4FHE.HasteBoots.NativeGoldVectorEventLaw
public import FormalProof4FHE.HasteBoots.NativeRootExtensionMentions
import all Init.Data.String.Defs
@[expose] public section

/-! What is fixed at the first positive read of the first-reduction stream of
a finished single native ZeroCheck. The stream input ends with the frame of
the sent first messages followed by the vector header, so equal inputs carry
equal first messages. The equality draw is the draw before the first-reduction
draw, so its coefficients are fixed on the receipt-completed fibre up to the
whole-program receipt events. The request extends the parent by frames that
avoid every marker the verifier never writes. The hiding event of the actual
draw is an event of the canonical collector on the request input.

Claimed: these deterministic facts for one or two finished runs. Not claimed:
any probability bound. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFirstFixation
open NativeGoldSingleZeroVerifier (execute initial)
open NativeGoldPackedShape (Shape)
open NativeGoldPackedZeroWire (Instance First)
open NativeGoldPackedZeroVerifier (Draw Subclaim Request)
open NativeGoldPackedZeroFieldInvariant (fieldPhase)
open NativeGoldSingleZeroFrameBounds (Small)
open NativeGoldSingleFirstMeaning (challengeWords)
open NativeGoldPackedFirstReduction (mixingValue pointValue)
open NativeGoldVectorEventLaw (Collected rows)
open NativeTranscript (Transcript utf8)
open NativeTranscriptExtension (Extends)
open NativeTranscriptFraming (Framed AvoidingExtension)
open TranscriptFrame (Frame encodeMany)
open NativeFields (Goldilocks goldilocksModulus)
open InputIndexedOracle (World)
open OracleProgram (Program run runPrefix)
noncomputable section

/-- The three frames of the typed base-field vector header of a request. -/
def header (request : Request) : List Frame :=
  [⟨1,utf8 "typed request kind",TypedFieldRequest.kindBytes .vector⟩,
   ⟨1,utf8 "field challenge kind",utf8 "prime vector"⟩,
   ⟨4,request.label,TranscriptFrame.littleEndian 16 goldilocksModulus ++ TranscriptFrame.littleEndian 8 request.count.val⟩]

/-- The frame binding the sent first messages. -/
def firstFrame (first : First) : Frame :=
  ⟨1,utf8 "packed zero first message",NativeGoldPackedZeroWire.firstCodec.encode first⟩

theorem encodeMany_append (first later : List Frame) :
    encodeMany (first++later) = encodeMany first ++ encodeMany later := by
  induction first with
  | nil => rfl
  | cons _ _ ih => simp only [List.cons_append,TranscriptFrame.encodeMany,ih,List.append_assoc]

theorem pending_input (request : Request) :
    (fieldPhase request).pending.input = request.before.input ++ encodeMany (header request) := by
  change (NativePrimeRequest.prepare request.before .vector).input ++ TranscriptFrame.encode _ = _
  rw [NativePrimeRequest.prepare_input]
  simp only [header,TranscriptFrame.encodeMany,List.append_nil,List.append_assoc]

theorem header_valid (request : Request) (fits : request.label.length < TranscriptFrame.lengthLimit) :
    ∀ frame ∈ header request, TranscriptFrame.Valid frame := by
  intro frame member
  simp only [header,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl
  · unfold TranscriptFrame.Valid; decide +kernel
  · unfold TranscriptFrame.Valid; decide +kernel
  · exact ⟨fits,by simp only [List.length_append,TranscriptFrame.littleEndian_length]; decide +kernel⟩

/-- The first-reduction request input is a valid frame list ending with the
first-message frame and the vector header. -/
theorem first_draw_frames (parent : Transcript) (shape : Shape) (proof : Instance) (fuel : ℕ) (world : World)
    (small : Small shape) (framed : Framed parent) (draw : Draw)
    (member : draw ∈ (execute shape proof fuel (initial parent shape proof) world).1.inner.draws)
    (width : ℕ) (purpose : draw.request.purpose = .first width) :
    ∃ before : List Frame, (∀ frame ∈ before, TranscriptFrame.Valid frame) ∧
      (fieldPhase draw.request).pending.input = encodeMany (before ++ firstFrame proof.first :: header draw.request) ∧
      draw.request.label = utf8 "packed zero atomic first coins v4" := by
  obtain ⟨tick,beforeAt,label⟩ := NativeGoldSingleZeroDrawLayout.first_request parent shape proof fuel world draw member width purpose
  obtain ⟨frames,bytes,valid⟩ := NativeTranscriptFraming.of_extension framed
    (NativeGoldSingleZeroTranscriptExtension.execute_extension parent shape proof tick world small)
  refine ⟨frames,valid,?_,label⟩
  rw [pending_input,beforeAt]
  change ((execute shape proof tick (initial parent shape proof) world).1.inner.state.transcript.input ++
    TranscriptFrame.encode (firstFrame proof.first)) ++ encodeMany (header draw.request) = _
  rw [bytes,encodeMany_append]
  simp only [TranscriptFrame.encodeMany,List.append_assoc]

/-- Equal first-reduction request inputs of two runs carry equal first messages. -/
theorem first_message_eq (parent otherParent : Transcript) (shape otherShape : Shape) (proof otherProof : Instance)
    (fuel otherFuel : ℕ) (world other : World) (small : Small shape) (otherSmall : Small otherShape)
    (framed : Framed parent) (otherFramed : Framed otherParent)
    (checked : NativeGoldPackedChecks.checkFirst shape proof.first = true)
    (otherChecked : NativeGoldPackedChecks.checkFirst otherShape otherProof.first = true)
    (draw otherDraw : Draw)
    (member : draw ∈ (execute shape proof fuel (initial parent shape proof) world).1.inner.draws)
    (otherMember : otherDraw ∈ (execute otherShape otherProof otherFuel (initial otherParent otherShape otherProof) other).1.inner.draws)
    (width otherWidth : ℕ) (purpose : draw.request.purpose = .first width)
    (otherPurpose : otherDraw.request.purpose = .first otherWidth)
    (same : (fieldPhase draw.request).pending.input = (fieldPhase otherDraw.request).pending.input) :
    proof.first = otherProof.first := by
  obtain ⟨left,leftValid,leftBytes,leftLabel⟩ := first_draw_frames parent shape proof fuel world small framed draw member width purpose
  obtain ⟨right,rightValid,rightBytes,rightLabel⟩ := first_draw_frames otherParent otherShape otherProof otherFuel other otherSmall
    otherFramed otherDraw otherMember otherWidth otherPurpose
  have labelFits : (utf8 "packed zero atomic first coins v4").length < TranscriptFrame.lengthLimit := by decide +kernel
  have firstValid (candidate : Shape) (certificate : Instance) (tiny : Small candidate)
      (accepted : NativeGoldPackedChecks.checkFirst candidate certificate.first = true) :
      TranscriptFrame.Valid (firstFrame certificate.first) :=
    ⟨by change (utf8 "packed zero first message").length < TranscriptFrame.lengthLimit; decide +kernel,
      NativeGoldSingleZeroFrameBounds.first_fits candidate certificate.first tiny accepted⟩
  have allValid (frames : List Frame) (valid : ∀ frame ∈ frames, TranscriptFrame.Valid frame) (first : First)
      (firstFits : TranscriptFrame.Valid (firstFrame first)) (request : Request)
      (fits : request.label.length < TranscriptFrame.lengthLimit) :
      ∀ frame ∈ frames ++ firstFrame first :: header request, TranscriptFrame.Valid frame := by
    intro frame inside
    rcases List.mem_append.mp inside with old | added
    · exact valid frame old
    · rcases List.mem_cons.mp added with rfl | tail
      · exact firstFits
      · exact header_valid request fits frame tail
  have lists := TranscriptFrame.encodeMany_injective _ _
    (allValid left leftValid proof.first (firstValid shape proof small checked) draw.request (by rw [leftLabel]; exact labelFits))
    (allValid right rightValid otherProof.first (firstValid otherShape otherProof otherSmall otherChecked) otherDraw.request
      (by rw [rightLabel]; exact labelFits))
    (leftBytes.symm.trans (same.trans rightBytes))
  have tails := (List.append_inj' lists (by simp only [header,List.length_cons,List.length_nil])).2
  have frames := (List.cons.inj tails).1
  exact NativeGoldPackedZeroWire.firstCodec.encode_injective (congrArg Frame.message frames)

/-- The first-reduction draw of a finished run is the second recorded draw. -/
theorem first_at (parent : Transcript) (shape : Shape) (proof : Instance) (fuel : ℕ) (world : World)
    (output : List Subclaim)
    (finished : (execute shape proof fuel (initial parent shape proof) world).1.inner.control = .finished output)
    (draw : Draw) (member : draw ∈ (execute shape proof fuel (initial parent shape proof) world).1.inner.draws)
    (width : ℕ) (purpose : draw.request.purpose = .first width) :
    (execute shape proof fuel (initial parent shape proof) world).1.inner.draws[1]? = some draw := by
  obtain ⟨equality,first,layout,⟨_,_,_,equalityPurpose⟩,_,rounds⟩ :=
    NativeGoldSingleZeroDrawLayout.finished_layout parent shape proof fuel world output finished
  rw [layout] at member ⊢
  rcases List.mem_cons.mp member with rfl | rest
  · rw [equalityPurpose] at purpose
    cases purpose
  · rcases List.mem_cons.mp rest with rfl | tail
    · rfl
    · obtain ⟨entry,inside,rfl⟩ := List.mem_map.mp tail
      obtain ⟨_,_,roundPurpose⟩ := rounds entry inside
      rw [roundPurpose] at purpose
      cases purpose

/-- The equality draw of a finished run is the first recorded draw. -/
theorem equality_at (parent : Transcript) (shape : Shape) (proof : Instance) (fuel : ℕ) (world : World)
    (output : List Subclaim)
    (finished : (execute shape proof fuel (initial parent shape proof) world).1.inner.control = .finished output)
    (draw : Draw) (member : draw ∈ (execute shape proof fuel (initial parent shape proof) world).1.inner.draws)
    (index : NativeUsizeMessage.Usize) (width vars : ℕ) (purpose : draw.request.purpose = .equality index width vars) :
    (execute shape proof fuel (initial parent shape proof) world).1.inner.draws[0]? = some draw := by
  obtain ⟨equality,first,layout,_,⟨_,firstPurpose⟩,rounds⟩ :=
    NativeGoldSingleZeroDrawLayout.finished_layout parent shape proof fuel world output finished
  rw [layout] at member ⊢
  rcases List.mem_cons.mp member with rfl | rest
  · rfl
  · rcases List.mem_cons.mp rest with rfl | tail
    · rw [firstPurpose] at purpose
      cases purpose
    · obtain ⟨entry,inside,rfl⟩ := List.mem_map.mp tail
      obtain ⟨_,_,roundPurpose⟩ := rounds entry inside
      rw [roundPurpose] at purpose
      cases purpose

/-- The equality coefficients are fixed on the receipt-completed fibre of the
first read of the first-reduction stream, up to the receipt collision event. -/
theorem equality_on_fiber {A : Type} (program : Program A) (parent otherParent : Transcript) (shape otherShape : Shape)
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
    (equality otherEquality draw otherDraw : Draw)
    (equalityMember : equality ∈ (execute shape proof fuel (initial parent shape proof) world).1.inner.draws)
    (otherEqualityMember : otherEquality ∈
      (execute otherShape otherProof otherFuel (initial otherParent otherShape otherProof) other).1.inner.draws)
    (member : draw ∈ (execute shape proof fuel (initial parent shape proof) world).1.inner.draws)
    (otherMember : otherDraw ∈ (execute otherShape otherProof otherFuel (initial otherParent otherShape otherProof) other).1.inner.draws)
    {index otherIndex : NativeUsizeMessage.Usize} {vars otherVars equalityWidth otherEqualityWidth width otherWidth : ℕ}
    (equalityPurpose : equality.request.purpose = .equality index equalityWidth vars)
    (otherEqualityPurpose : otherEquality.request.purpose = .equality otherIndex otherEqualityWidth otherVars)
    (purpose : draw.request.purpose = .first width) (otherPurpose : otherDraw.request.purpose = .first otherWidth)
    (same : (fieldPhase draw.request).pending.input = (fieldPhase otherDraw.request).pending.input)
    (first : ProgramFirstStreamRead.First program world (fieldPhase draw.request).pending.input)
    (fiber : (ReceiptCandidateCompletion.extend (fun candidate => runPrefix first.position program candidate) other).run =
      (ReceiptCandidateCompletion.extend (fun candidate => runPrefix first.position program candidate) world).run)
    (safe : ¬ ProgramReceiptCoverage.Bad program world) (otherSafe : ¬ ProgramReceiptCoverage.Bad program other) :
    otherEquality.coefficients.values = equality.coefficients.values ∨ ProgramReceiptCollision.Bad program world :=
  NativeGoldSingleZeroReturned.indexed_draw_values_on_fiber program parent otherParent shape otherShape proof otherProof
    fuel otherFuel world other small otherSmall framed otherFramed history otherHistory 0 1 0 1
    equality otherEquality draw otherDraw (by decide) (by decide)
    (equality_at parent shape proof fuel world output finished equality equalityMember index equalityWidth vars equalityPurpose)
    (first_at parent shape proof fuel world output finished draw member width purpose)
    (equality_at otherParent otherShape otherProof otherFuel other otherOutput otherFinished otherEquality otherEqualityMember
      otherIndex otherEqualityWidth otherVars otherEqualityPurpose)
    (first_at otherParent otherShape otherProof otherFuel other otherOutput otherFinished otherDraw otherMember otherWidth otherPurpose)
    rfl same first fiber safe otherSafe

/-- The first-reduction request extends the parent by frames avoiding every
marker the single verifier never writes. -/
theorem first_draw_avoiding (parent : Transcript) (shape : Shape) (proof : Instance) (fuel : ℕ) (world : World)
    (small : Small shape) (checked : NativeGoldPackedChecks.checkFirst shape proof.first = true) (draw : Draw)
    (member : draw ∈ (execute shape proof fuel (initial parent shape proof) world).1.inner.draws)
    (width : ℕ) (purpose : draw.request.purpose = .first width)
    (marker : Frame) (safe : NativeGoldSingleZeroMarkerExtension.Marker marker) :
    AvoidingExtension marker parent (fieldPhase draw.request).pending := by
  obtain ⟨tick,beforeAt,label⟩ := NativeGoldSingleZeroDrawLayout.first_request parent shape proof fuel world draw member width purpose
  have reached := NativeGoldSingleZeroMarkerExtension.execute_avoiding parent shape proof tick world small marker safe
  have bound : AvoidingExtension marker (execute shape proof tick (initial parent shape proof) world).1.inner.state.transcript
      (NativeGoldSingleZeroWire.bindFirst (execute shape proof tick (initial parent shape proof) world).1.inner.state.transcript
        proof.first) :=
    AvoidingExtension.absorb marker _ (firstFrame proof.first)
      ⟨by change (utf8 "packed zero first message").length < TranscriptFrame.lengthLimit; decide +kernel,
        NativeGoldSingleZeroFrameBounds.first_fits shape proof.first small checked⟩
      (fun equal => safe.2 _ (by simp [firstFrame]) (congrArg (·.label) equal))
  change AvoidingExtension marker parent
    (NativePrimeRequest.phase goldilocksModulus draw.request.before .vector draw.request.label draw.request.count).pending
  rw [beforeAt,label]
  have typed : AvoidingExtension marker
      (NativeGoldSingleZeroWire.bindFirst (execute shape proof tick (initial parent shape proof) world).1.inner.state.transcript proof.first)
      (TypedFieldRequest.prepare (NativeGoldSingleZeroWire.bindFirst
        (execute shape proof tick (initial parent shape proof) world).1.inner.state.transcript proof.first) .vector) :=
    AvoidingExtension.absorb marker _ ⟨1,utf8 "typed request kind",TypedFieldRequest.kindBytes .vector⟩
      (by unfold TranscriptFrame.Valid; decide +kernel)
      (fun equal => safe.2 _ (by simp) (congrArg (·.label) equal))
  have prime : AvoidingExtension marker
      (TypedFieldRequest.prepare (NativeGoldSingleZeroWire.bindFirst
        (execute shape proof tick (initial parent shape proof) world).1.inner.state.transcript proof.first) .vector)
      (NativePrimeRequest.prepare (NativeGoldSingleZeroWire.bindFirst
        (execute shape proof tick (initial parent shape proof) world).1.inner.state.transcript proof.first) .vector) :=
    AvoidingExtension.absorb marker _ ⟨1,utf8 "field challenge kind",utf8 "prime vector"⟩
      (by unfold TranscriptFrame.Valid; decide +kernel)
      (fun equal => safe.2 _ (by simp) (congrArg (·.label) equal))
  exact reached.trans (bound.trans (typed.trans (prime.trans
    (AvoidingExtension.beginField marker _ (utf8 "packed zero atomic first coins v4") goldilocksModulus draw.request.count.val
      (by decide +kernel) (by rw [safe.1]; decide)))))

/-- The hiding relation of the actual first-reduction draw is an event of the
canonical collector on the request input. -/
theorem hiding_collected (world : World) (shape : Shape) (proof : Instance) (machine : NativeGoldPackedZeroVerifier.Machine)
    (draw : Draw) (first : NativeGoldCoefficientsQuery.Pair) (claim : List NativeFieldRepresentation.GoldWord)
    (points : List (List NativeFieldRepresentation.GoldWord))
    (facts : NativeGoldSingleFirstData.Facts world shape proof machine draw first claim points)
    (difference : Fin shape.width.val → Polynomial Goldilocks)
    (hides : ∀ lane, PackedZeroMixing.RowHides difference
      (mixingValue shape.width.val machine.state.mixing facts.mixingSize lane,
        pointValue shape.width.val (challengeWords shape draw) facts.pointSize lane)) :
    Collected (shape.width.val*shape.width.val+shape.width.val)
      (fun values => ∀ lane, PackedZeroMixing.RowHides difference (rows shape.width.val values lane))
      (fieldPhase draw.request).pending.input world := by
  obtain ⟨budget,values⟩ := NativeGoldPackedZeroFieldInvariant.draw_values facts.completed
  have atCount (count : ℕ) (equal : draw.request.count.val = count) :
      NativeFieldVectorLaw.values goldilocksModulus budget count (fieldPhase draw.request) world =
        some (fun row : Fin count => (draw.coefficients.values[row.val]?.getD 0 : Goldilocks)) := by
    cases equal
    exact values
  have size : draw.coefficients.values.length = shape.width.val*shape.width.val+shape.width.val := by
    have total := facts.completed.1.1
    rw [facts.completed.2.1,Nat.zero_add,facts.requested] at total
    exact total
  apply NativeGoldVectorEventLaw.collected_of_phase _ _ (fieldPhase draw.request) world rfl
  refine ⟨budget,?_⟩
  rw [atCount _ facts.requested]
  intro lane
  have exact (position : ℕ) (inside : position < draw.coefficients.values.length) :
      NativeFieldRepresentation.goldValue (NativePrimeRequest.goldWord draw.coefficients.values[position]) =
        (draw.coefficients.values[position]?.getD 0 : Goldilocks) := by
    have canonical := facts.completed.1.2.1 _ (List.getElem_mem inside)
    simp only [List.getElem?_eq_getElem inside,Option.getD_some,NativeFieldRepresentation.goldValue,
      NativePrimeRequest.goldWord_exact _ canonical]
  have row : rows shape.width.val (fun row : Fin (shape.width.val*shape.width.val+shape.width.val) =>
      (draw.coefficients.values[row.val]?.getD 0 : Goldilocks)) lane =
      (mixingValue shape.width.val machine.state.mixing facts.mixingSize lane,
        pointValue shape.width.val (challengeWords shape draw) facts.pointSize lane) := by
    apply Prod.ext
    · funext column
      rw [NativeGoldVectorEventLaw.rows_matrix]
      have address := NativeGoldMatrixMeaning.address_bound shape.width.val lane column
      have inside : lane.val*shape.width.val+column.val < draw.coefficients.values.length := by omega
      have word : machine.state.mixing[lane.val*shape.width.val+column.val]? =
          some (NativePrimeRequest.goldWord draw.coefficients.values[lane.val*shape.width.val+column.val]) := by
        rw [facts.mixing,List.getElem?_take,ite_eq_left address,List.getElem?_map,List.getElem?_eq_getElem inside]
        rfl
      obtain ⟨_,found⟩ := List.getElem?_eq_some_iff.mp word
      change _ = NativeFieldRepresentation.goldValue (machine.state.mixing[lane.val*shape.width.val+column.val]'_)
      rw [found,exact _ inside]
    · rw [NativeGoldVectorEventLaw.rows_point]
      have inside : shape.width.val*shape.width.val+lane.val < draw.coefficients.values.length := by
        have := lane.isLt
        omega
      have word : (challengeWords shape draw)[lane.val]? =
          some (NativePrimeRequest.goldWord draw.coefficients.values[shape.width.val*shape.width.val+lane.val]) := by
        simp only [challengeWords,List.getElem?_drop,List.getElem?_map,List.getElem?_eq_getElem inside,Option.map_some]
      obtain ⟨_,found⟩ := List.getElem?_eq_some_iff.mp word
      change _ = NativeFieldRepresentation.goldValue ((challengeWords shape draw)[lane.val]'_)
      rw [found,exact _ inside]
  rw [row]
  exact hides lane

end
end FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFirstFixation
