module
public import FormalProof4FHE.HasteBoots.NativeGoldSingleZeroProgress
public import FormalProof4FHE.HasteBoots.NativeGoldPackedChallengeMeaning
public import FormalProof4FHE.HasteBoots.ReceiptDigestFixation
public import FormalProof4FHE.HasteBoots.QuotedReceiptFirstRead
public import FormalProof4FHE.HasteBoots.NativeGoldSingleZeroTranscriptExtension
public import FormalProof4FHE.HasteBoots.ProgramFirstReadFiber
public import FormalProof4FHE.HasteBoots.ProgramReceiptCollision
public import FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFieldInvariant
import all FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPublicFactor
@[expose] public section

/-! Initialized return contracts of the actual single ZeroCheck execution.
Common arithmetic contracts are used only after their invariant has been
proved for this single run and its actual field requests. No batch run or
batch transcript equation is assumed. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldSingleZeroReturned
open NativeGoldSingleZeroVerifier
open NativeGoldPackedShape (Shape)
open NativeGoldPackedZeroWire (Instance)
open NativeGoldPackedZeroVerifier (Subclaim CompletedRound)
open NativeGoldPackedZeroDimensions (Geometry)
open NativeTranscript (Transcript)
open InputIndexedOracle (World)

theorem returned (parent : Transcript) (shape : Shape) (proof : Instance) (fuel : ℕ) (world : World)
    (output : List Subclaim) (finished : (execute shape proof fuel (initial parent shape proof) world).1.inner.control = .finished output) :
    ∃ bound info, NativeGoldSingleZeroWire.begin parent shape proof = .ok (bound,info) ∧
      ∃ (geometry : Geometry (statement shape) (certificate proof)) (first : NativeGoldCoefficientsQuery.Pair),
        NativeGoldPackedZeroReturned.Contract geometry (execute shape proof fuel (initial parent shape proof) world).1.inner first output ∧
        output.length = 1 := by
  cases accepted : NativeGoldSingleZeroWire.begin parent shape proof with
  | error reason =>
      have terminal := execute_terminal shape proof fuel (initial parent shape proof) world
        (Or.inr ⟨.invalidFirst,by simp only [initial,accepted]⟩)
      rw [terminal] at finished
      simp only [initial,accepted] at finished
      cases finished
  | ok pair =>
      rcases pair with ⟨bound,info⟩
      obtain ⟨geometry⟩ := NativeGoldSingleZeroProgress.begin_geometry parent bound shape proof info accepted
      have valid := NativeGoldSingleZeroProgress.execute_valid shape proof geometry fuel _ world
        (NativeGoldSingleZeroProgress.initial_valid parent bound shape proof info accepted geometry)
      obtain ⟨first,contract⟩ := NativeGoldPackedZeroReturned.contract_of_finished geometry _ output valid finished
      exact ⟨bound,info,rfl,geometry,first,contract,contract.count⟩

theorem single (parent : Transcript) (shape : Shape) (proof : Instance) (fuel : ℕ) (world : World)
    (output : List Subclaim) (finished : (execute shape proof fuel (initial parent shape proof) world).1.inner.control = .finished output) :
    ∃ claim, output = [claim] ∧ claim.query.length = shape.numVariables.val ∧
      claim.expected.length = shape.width.val ∧ claim.equality.length = shape.width.val := by
  obtain ⟨_,_,_,geometry,_,contract,count⟩ := returned parent shape proof fuel world output finished
  obtain ⟨claim,same⟩ := List.length_eq_one_iff.mp count
  have dimensions := contract.dimensions claim (by rw [same]; exact List.mem_cons_self)
  have firstAt : geometry.first = shape := Option.some.inj geometry.head.symm
  exact ⟨claim,same,by simpa only [firstAt] using dimensions.2⟩

theorem query_valid (parent : Transcript) (shape : Shape) (proof : Instance) (fuel : ℕ) (world : World)
    (output : List Subclaim) (finished : (execute shape proof fuel (initial parent shape proof) world).1.inner.control = .finished output) :
    ∃ (geometry : Geometry (statement shape) (certificate proof)) (first : NativeGoldCoefficientsQuery.Pair),
      NativeGoldPackedZeroReturned.Contract geometry (execute shape proof fuel (initial parent shape proof) world).1.inner first output ∧
      ∀ pair ∈ first::(execute shape proof fuel (initial parent shape proof) world).1.inner.state.tail,
        NativeGoldMatrix.validate pair.zero shape.width.val = true ∧ NativeGoldMatrix.validate pair.one shape.width.val = true := by
  obtain ⟨_,_,_,geometry,first,contract,_⟩ := returned parent shape proof fuel world output finished
  have valid := NativeGoldPackedZeroPublicFactor.contract_query_valid geometry _ first output contract world
    (NativeGoldSingleZeroFieldInvariant.initialized world parent shape proof fuel).1
  have firstAt : geometry.first = shape := Option.some.inj geometry.head.symm
  exact ⟨geometry,first,contract,by simpa only [firstAt] using valid⟩

theorem completed_round (parent : Transcript) (shape : Shape) (proof : Instance) (fuel : ℕ) (world : World)
    (output : List Subclaim) (finished : (execute shape proof fuel (initial parent shape proof) world).1.inner.control = .finished output)
    (position : ℕ) (entry : CompletedRound)
    (found : (execute shape proof fuel (initial parent shape proof) world).1.inner.rounds[position]? = some entry) :
    NativeGoldPackedZeroProgress.RoundValid (certificate proof) shape.width.val position entry ∧
      NativeGoldPackedZeroFieldInvariant.DrawValid world entry.draw ∧
      (entry.draw.coefficients.values.map NativePrimeRequest.goldWord).length = shape.width.val := by
  obtain ⟨_,_,_,geometry,_,contract,_⟩ := returned parent shape proof fuel world output finished
  obtain ⟨_,_,initialExpected,_,_,_,_,_,_,_,chain⟩ := contract.progress.origin
  have firstAt : geometry.first = shape := Option.some.inj geometry.head.symm
  have atIndex := NativeGoldPackedZeroProgress.chain_at (certificate proof) geometry.first.width.val 0 initialExpected _ _ chain position entry found
  have round : NativeGoldPackedZeroProgress.RoundValid (certificate proof) shape.width.val position entry := by
    simpa only [firstAt,Nat.zero_add] using atIndex
  have member := contract.progress.draws entry (List.mem_of_getElem? found)
  have draw := NativeGoldSingleZeroFieldInvariant.completed_draw world parent shape proof fuel entry.draw member
  exact ⟨round,draw.1,draw.2.1.trans round.count⟩

/-- The first reduction draw in a completed single verifier is the
entry immediately before the tail-round suffix. -/
theorem completed_first_draw_at (parent : Transcript) (shape : Shape) (proof : Instance)
    (fuel : ℕ) (world : World) (output : List Subclaim)
    (finished : (execute shape proof fuel (initial parent shape proof) world).1.inner.control = .finished output) :
    let machine := (execute shape proof fuel (initial parent shape proof) world).1.inner
    ∃ firstDraw,
      machine.draws[machine.draws.length - machine.rounds.length - 1]? = some firstDraw ∧
      firstDraw.request.purpose = .first shape.width.val ∧
      machine.state.mixing = (firstDraw.coefficients.values.map NativePrimeRequest.goldWord).take
        (shape.width.val * shape.width.val) ∧
      NativeGoldPackedChallengePair.challengePair
        ((firstDraw.coefficients.values.map NativePrimeRequest.goldWord).drop
          (shape.width.val * shape.width.val)) = machine.state.firstPair := by
  obtain ⟨_, _, _, geometry, _, contract, _⟩ := returned parent shape proof fuel world output finished
  have same : geometry.first = shape := Option.some.inj geometry.head.symm
  simpa only [same] using NativeGoldPackedZeroProgress.first_draw_at contract.progress

/-- The tail round at position `position` uses the draw at the same
relative position in the final draw-log suffix. -/
theorem completed_round_draw_at (parent : Transcript) (shape : Shape) (proof : Instance)
    (fuel : ℕ) (world : World) (output : List Subclaim)
    (finished : (execute shape proof fuel (initial parent shape proof) world).1.inner.control = .finished output)
    (position : ℕ) (entry : CompletedRound)
    (found : (execute shape proof fuel (initial parent shape proof) world).1.inner.rounds[position]? = some entry) :
    let machine := (execute shape proof fuel (initial parent shape proof) world).1.inner
    machine.draws[machine.draws.length - machine.rounds.length + position]? = some entry.draw := by
  obtain ⟨_, _, _, _, _, contract, _⟩ := returned parent shape proof fuel world output finished
  exact NativeGoldPackedZeroProgress.round_draw_at contract.progress position entry found

/-- Read the round matrices directly from the canonical values in the actual
completed native sampler state. -/
theorem completed_round_pair_value (parent : Transcript) (shape : Shape) (proof : Instance)
    (fuel : ℕ) (world : World) (output : List Subclaim)
    (finished : (execute shape proof fuel (initial parent shape proof) world).1.inner.control = .finished output)
    (position : ℕ) (entry : CompletedRound)
    (found : (execute shape proof fuel (initial parent shape proof) world).1.inner.rounds[position]? = some entry)
    (positive : shape.width.val ≠ 0) (squareFits : shape.width.val * shape.width.val < 2 ^ 64)
    (small : 2 * shape.width.val ≤ NativeFields.goldilocksModulus) :
    NativeGoldPackedMeaning.pairValue shape.width.val entry.pair =
      PackedSumcheckRound.challengePair (NativePackedInterpolation.nodes NativeFields.goldilocksModulus small)
        (fun row : Fin shape.width.val =>
          (entry.draw.coefficients.values[row.val]?.getD 0 : NativeFields.Goldilocks)) := by
  obtain ⟨round, valid, length⟩ := completed_round parent shape proof fuel world output finished position entry found
  have count : entry.draw.coefficients.values.length = shape.width.val := by simpa only [List.length_map] using length
  let words (row : Fin shape.width.val) :=
    NativePrimeRequest.goldWord (entry.draw.coefficients.values[row.val]?.getD 0)
  have wordsList : List.ofFn words = entry.challenges := by
    rw [round.values]
    apply List.ext_getElem
    · simpa only [List.length_ofFn] using length.symm
    · intro row _ inside
      have bound : row < entry.draw.coefficients.values.length := by simpa only [List.length_map] using inside
      simp only [List.getElem_ofFn, words, List.getElem?_eq_getElem bound, Option.getD_some, List.getElem_map]
  have meaning := NativeGoldPackedChallengeMeaning.semantic shape.width.val words positive squareFits small entry.pair
    (wordsList.symm ▸ round.pair)
  have values (row : Fin shape.width.val) : NativeFieldRepresentation.goldValue (words row) =
      (entry.draw.coefficients.values[row.val]?.getD 0 : NativeFields.Goldilocks) := by
    have bound : row.val < entry.draw.coefficients.values.length := by rw [count]; exact row.isLt
    have canonical := valid.1.2.1 _ (List.getElem_mem bound)
    simp only [words, List.getElem?_eq_getElem bound, Option.getD_some,
      NativeFieldRepresentation.goldValue, NativePrimeRequest.goldWord_exact _ canonical]
  simpa only [values] using meaning

/-- Erasure by an actual completed round implies the canonical sampler
event, with the round's original request and no replacement draw. -/
theorem completed_round_erasure_event (parent : Transcript) (shape : Shape) (proof : Instance)
    (fuel : ℕ) (world : World) (output : List Subclaim)
    (finished : (execute shape proof fuel (initial parent shape proof) world).1.inner.control = .finished output)
    (position : ℕ) (entry : CompletedRound)
    (found : (execute shape proof fuel (initial parent shape proof) world).1.inner.rounds[position]? = some entry)
    (positive : shape.width.val ≠ 0) (squareFits : shape.width.val * shape.width.val < 2 ^ 64)
    (small : 2 * shape.width.val ≤ NativeFields.goldilocksModulus) {n : ℕ}
    (table : MatrixFold.Cube (n + 1) → Fin shape.width.val → NativeFields.Goldilocks)
    (erased : MatrixFold.foldFirst (NativeGoldPackedMeaning.pairValue shape.width.val entry.pair) table = 0) :
    ∃ budget, (NativeFieldVectorLaw.values NativeFields.goldilocksModulus budget shape.width.val
      (NativeGoldPackedZeroFieldInvariant.fieldPhase entry.draw.request) world).elim False
        (fun points => MatrixFold.foldFirst
          (PackedSumcheckRound.challengePair (NativePackedInterpolation.nodes NativeFields.goldilocksModulus small) points)
          table = 0) := by
  obtain ⟨round, valid, _⟩ := completed_round parent shape proof fuel world output finished position entry found
  obtain ⟨budget, values⟩ := NativeGoldPackedZeroFieldInvariant.draw_values valid
  have atWidth (width : ℕ) (equal : entry.draw.request.count.val = width) :
      NativeFieldVectorLaw.values NativeFields.goldilocksModulus budget width
        (NativeGoldPackedZeroFieldInvariant.fieldPhase entry.draw.request) world =
        some (fun row : Fin width =>
          (entry.draw.coefficients.values[row.val]?.getD 0 : NativeFields.Goldilocks)) := by
    cases equal
    exact values
  refine ⟨budget, ?_⟩
  rw [atWidth _ round.count]
  change MatrixFold.foldFirst _ table = 0
  rw [← completed_round_pair_value parent shape proof fuel world output finished position entry found positive squareFits small]
  exact erased

/-- A completed tail round locates the earliest positive read of its
original stream in any containing program history. -/
theorem completed_round_first_read {A : Type} (program : OracleProgram.Program A)
    (parent : Transcript) (shape : Shape) (proof : Instance) (fuel : ℕ) (world : World)
    (output : List Subclaim)
    (finished : (execute shape proof fuel (initial parent shape proof) world).1.inner.control = .finished output)
    (position : ℕ) (entry : CompletedRound)
    (found : (execute shape proof fuel (initial parent shape proof) world).1.inner.rounds[position]? = some entry)
    (positive : shape.width.val ≠ 0)
    (history : (execute shape proof fuel (initial parent shape proof) world).2.Sublist
      (OracleProgram.run program world).run.2) :
    Nonempty (ProgramFirstStreamRead.First program world
      (NativeGoldPackedZeroFieldInvariant.fieldPhase entry.draw.request).pending.input) := by
  obtain ⟨_, _, _, _, _, contract, _⟩ := returned parent shape proof fuel world output finished
  have member := contract.progress.draws entry (List.mem_of_getElem? found)
  have source := (NativeGoldSingleZeroFieldInvariant.initialized_history world parent shape proof fuel).1 entry.draw member
  obtain ⟨round, valid, _⟩ := completed_round parent shape proof fuel world output finished position entry found
  apply NativeFieldCollectorLogs.first program (NativeFieldCollectorLogs.mono source.1 history) valid.2.1
  · exact round.count ▸ positive
  · decide

/-- Matching receipt messages fix the actual complete coefficient lists
on a receipt-completed replay fiber, up to a receipt digest collision. -/
theorem draw_values_eq_or_receipt_collision {A : Type}
    {past : World → NativeTranscript.Execution A} (replay : ObservationReplay.Replayable past)
    (world other : World) (left right : NativeGoldPackedZeroVerifier.Draw)
    (leftValid : NativeGoldPackedZeroFieldInvariant.DrawValid world left)
    (rightValid : NativeGoldPackedZeroFieldInvariant.DrawValid other right)
    (leftNamed : left.coefficients.phase.consumed ∈ ReceiptPayloadView.payloads (past world).run.2)
    (rightNamed : right.coefficients.phase.consumed ∈ ReceiptPayloadView.payloads (past other).run.2)
    (same : (ReceiptCandidateCompletion.extend past other).run = (ReceiptCandidateCompletion.extend past world).run)
    (receipt : (NativeTranscript.receipt world left.coefficients.phase.consumed).run.1 =
      (NativeTranscript.receipt other right.coefficients.phase.consumed).run.1) :
    right.coefficients.values = left.coefficients.values ∨ ReceiptDigestFixation.Collision (past world).run.2 world := by
  have traced {candidate : World} {draw : NativeGoldPackedZeroVerifier.Draw}
      (valid : NativeGoldPackedZeroFieldInvariant.DrawValid candidate draw) :
      FieldConsumedReplay.Traced NativeFields.goldilocksModulus draw.coefficients := by
    obtain ⟨fuel, reached⟩ := valid.1.2.2.2.2.2.2
    rw [← reached]
    exact FieldConsumedReplay.execute _ _ _ _ (FieldConsumedReplay.initial _ _ _ rfl)
  exact ReceiptDigestFixation.coefficients_on_fiber replay world other
    NativeFields.goldilocksModulus (by decide) _ _ (traced leftValid) (traced rightValid)
    leftNamed rightNamed same (ReceiptDigestFixation.receipt_digest_equal _ _ _ _ receipt)

/-- Earlier round matrices agree across a receipt-completed replay fiber
once their matching receipt messages are identified in the prefix. -/
theorem round_pair_eq_or_receipt_collision {A : Type}
    {past : World → NativeTranscript.Execution A} (replay : ObservationReplay.Replayable past)
    (world other : World) (left right : CompletedRound)
    (leftValid : NativeGoldPackedZeroFieldInvariant.DrawValid world left.draw)
    (rightValid : NativeGoldPackedZeroFieldInvariant.DrawValid other right.draw)
    {leftProof rightProof : NativeGoldPackedZeroWire.Proof} {leftWidth rightWidth leftIndex rightIndex : ℕ}
    (leftRound : NativeGoldPackedZeroProgress.RoundValid leftProof leftWidth leftIndex left)
    (rightRound : NativeGoldPackedZeroProgress.RoundValid rightProof rightWidth rightIndex right)
    (leftNamed : left.draw.coefficients.phase.consumed ∈ ReceiptPayloadView.payloads (past world).run.2)
    (rightNamed : right.draw.coefficients.phase.consumed ∈ ReceiptPayloadView.payloads (past other).run.2)
    (same : (ReceiptCandidateCompletion.extend past other).run = (ReceiptCandidateCompletion.extend past world).run)
    (receipt : (NativeTranscript.receipt world left.draw.coefficients.phase.consumed).run.1 =
      (NativeTranscript.receipt other right.draw.coefficients.phase.consumed).run.1) :
    left.pair = right.pair ∨ ReceiptDigestFixation.Collision (past world).run.2 world := by
  obtain equal | collision := draw_values_eq_or_receipt_collision replay world other left.draw right.draw
    leftValid rightValid leftNamed rightNamed same receipt
  · have points : left.challenges = right.challenges := by
      rw [leftRound.values, rightRound.values, equal]
    exact Or.inl (Option.some.inj (leftRound.pair.symm.trans (points.symm ▸ rightRound.pair)))
  · exact Or.inr collision

/-- On the safe event, a receipt quoted in a later request is named before
that request's first positive read in the containing program. -/
theorem quoted_draw_named {A : Type} (program : OracleProgram.Program A)
    (parent : Transcript) (shape : Shape) (proof : Instance) (fuel : ℕ) (world : World)
    (draw : NativeGoldPackedZeroVerifier.Draw)
    (member : draw ∈ (execute shape proof fuel (initial parent shape proof) world).1.inner.draws)
    (history : (execute shape proof fuel (initial parent shape proof) world).2.Sublist
      (OracleProgram.run program world).run.2)
    (input : InputIndexedOracle.Input) (first : ProgramFirstStreamRead.First program world input)
    (quoted : ReceiptFrameView.frame world draw.coefficients.phase ∈ ReceiptFrameView.frames input)
    (safe : ¬ ProgramReceiptCoverage.Bad program world) :
    draw.coefficients.phase.consumed ∈
      ReceiptPayloadView.payloads (OracleProgram.runPrefix first.position program world).run.2 := by
  have source := (NativeGoldSingleZeroFieldInvariant.initialized_history world parent shape proof fuel).1 draw member
  exact QuotedReceiptFirstRead.named program world input draw.coefficients.phase
    first quoted (history.subset source.2) safe

/-- A later request fixes the recorded coefficients at matching earlier
draw offsets on its receipt-completed first-read fiber. -/
theorem indexed_draw_values_on_fiber {A : Type} (program : OracleProgram.Program A)
    (parent otherParent : Transcript) (shape otherShape : Shape) (proof otherProof : Instance)
    (fuel otherFuel : ℕ) (world other : World)
    (small : NativeGoldSingleZeroFrameBounds.Small shape)
    (otherSmall : NativeGoldSingleZeroFrameBounds.Small otherShape)
    (framed : NativeTranscriptFraming.Framed parent) (otherFramed : NativeTranscriptFraming.Framed otherParent)
    (history : (execute shape proof fuel (initial parent shape proof) world).2.Sublist (OracleProgram.run program world).run.2)
    (otherHistory : (execute otherShape otherProof otherFuel (initial otherParent otherShape otherProof) other).2.Sublist
      (OracleProgram.run program other).run.2)
    (i j otherI otherJ : ℕ) (left right : NativeGoldPackedZeroVerifier.Draw)
    (later otherLater : NativeGoldPackedZeroVerifier.Draw)
    (ordered : i < j) (otherOrdered : otherI < otherJ)
    (leftAt : (execute shape proof fuel (initial parent shape proof) world).1.inner.draws[i]? = some left)
    (laterAt : (execute shape proof fuel (initial parent shape proof) world).1.inner.draws[j]? = some later)
    (rightAt : (execute otherShape otherProof otherFuel (initial otherParent otherShape otherProof) other).1.inner.draws[otherI]? = some right)
    (otherLaterAt : (execute otherShape otherProof otherFuel (initial otherParent otherShape otherProof) other).1.inner.draws[otherJ]? = some otherLater)
    (gap : j - i = otherJ - otherI)
    (sameInput : (NativeGoldPackedZeroFieldInvariant.fieldPhase later.request).pending.input =
      (NativeGoldPackedZeroFieldInvariant.fieldPhase otherLater.request).pending.input)
    (first : ProgramFirstStreamRead.First program world
      (NativeGoldPackedZeroFieldInvariant.fieldPhase later.request).pending.input)
    (fiber : (ReceiptCandidateCompletion.extend (fun candidate => OracleProgram.runPrefix first.position program candidate) other).run =
      (ReceiptCandidateCompletion.extend (fun candidate => OracleProgram.runPrefix first.position program candidate) world).run)
    (safe : ¬ ProgramReceiptCoverage.Bad program world)
    (otherSafe : ¬ ProgramReceiptCoverage.Bad program other) :
    right.coefficients.values = left.coefficients.values ∨ ProgramReceiptCollision.Bad program world := by
  let past := fun candidate => OracleProgram.runPrefix first.position program candidate
  let input := (NativeGoldPackedZeroFieldInvariant.fieldPhase later.request).pending.input
  have leftFrame := NativeGoldSingleZeroTranscriptExtension.indexed_receipt_in_request parent shape proof fuel
    i j world small framed left later ordered leftAt laterAt
  have rightFrame := NativeGoldSingleZeroTranscriptExtension.indexed_receipt_in_request otherParent otherShape
    otherProof otherFuel otherI otherJ other otherSmall otherFramed right otherLater otherOrdered rightAt otherLaterAt
  have leftMember := List.mem_of_getElem? leftAt
  have rightMember := List.mem_of_getElem? rightAt
  have leftNamed := quoted_draw_named program parent shape proof fuel world left leftMember history
    input first (List.mem_of_getElem? leftFrame) safe
  let otherFirst := ProgramFirstReadFiber.transport first other
    (ReceiptCandidateCompletion.old_packet past world other fiber)
  have rightQuoted := List.mem_of_getElem? rightFrame
  rw [← sameInput] at rightQuoted
  have rightNamed := quoted_draw_named program otherParent otherShape otherProof otherFuel other
    right rightMember otherHistory input otherFirst rightQuoted otherSafe
  simp only [otherFirst, ProgramFirstReadFiber.position] at rightNamed
  have laterOrdinal := NativeGoldSingleZeroTranscriptExtension.draw_receipt_ordinal
    parent shape proof fuel j world small framed later laterAt
  have otherLaterOrdinal := NativeGoldSingleZeroTranscriptExtension.draw_receipt_ordinal
    otherParent otherShape otherProof otherFuel otherJ other otherSmall otherFramed otherLater otherLaterAt
  rw [sameInput, otherLaterOrdinal] at laterOrdinal
  have ordinal : (ReceiptFrameView.frames parent.input).length + i =
      (ReceiptFrameView.frames otherParent.input).length + otherI := by omega
  have receipt := NativeGoldSingleZeroTranscriptExtension.indexed_receipts_match parent otherParent
    shape otherShape proof otherProof fuel otherFuel world other small otherSmall framed otherFramed
    i j otherI otherJ left later right otherLater ordered otherOrdered
    leftAt laterAt rightAt otherLaterAt ordinal sameInput
  have leftValid := (NativeGoldSingleZeroFieldInvariant.completed_draw world parent shape proof fuel left leftMember).1
  have rightValid := (NativeGoldSingleZeroFieldInvariant.completed_draw other otherParent otherShape otherProof
    otherFuel right rightMember).1
  rcases draw_values_eq_or_receipt_collision (OracleProgram.prefix_replay first.position program) world other
      left right leftValid rightValid leftNamed rightNamed fiber receipt with equal | collision
  · exact Or.inl equal
  · exact Or.inr (ProgramReceiptCollision.prefix_covers program world first.position collision)

/-- Earlier recorded matrices are fixed on the later request's original
first-read fiber, up to the existing receipt coverage and collision events. -/
theorem indexed_round_pair_on_fiber {A : Type} (program : OracleProgram.Program A)
    (parent otherParent : Transcript) (shape otherShape : Shape) (proof otherProof : Instance)
    (fuel otherFuel : ℕ) (world other : World)
    (small : NativeGoldSingleZeroFrameBounds.Small shape)
    (otherSmall : NativeGoldSingleZeroFrameBounds.Small otherShape)
    (framed : NativeTranscriptFraming.Framed parent) (otherFramed : NativeTranscriptFraming.Framed otherParent)
    (history : (execute shape proof fuel (initial parent shape proof) world).2.Sublist (OracleProgram.run program world).run.2)
    (otherHistory : (execute otherShape otherProof otherFuel (initial otherParent otherShape otherProof) other).2.Sublist
      (OracleProgram.run program other).run.2)
    (i j otherI otherJ : ℕ) (left right : CompletedRound)
    (later otherLater : NativeGoldPackedZeroVerifier.Draw)
    (ordered : i < j) (otherOrdered : otherI < otherJ)
    (leftAt : (execute shape proof fuel (initial parent shape proof) world).1.inner.draws[i]? = some left.draw)
    (laterAt : (execute shape proof fuel (initial parent shape proof) world).1.inner.draws[j]? = some later)
    (rightAt : (execute otherShape otherProof otherFuel (initial otherParent otherShape otherProof) other).1.inner.draws[otherI]? = some right.draw)
    (otherLaterAt : (execute otherShape otherProof otherFuel (initial otherParent otherShape otherProof) other).1.inner.draws[otherJ]? = some otherLater)
    {leftIndex rightIndex : ℕ}
    (leftRound : NativeGoldPackedZeroProgress.RoundValid (certificate proof) shape.width.val leftIndex left)
    (rightRound : NativeGoldPackedZeroProgress.RoundValid (certificate otherProof) otherShape.width.val rightIndex right)
    (gap : j - i = otherJ - otherI)
    (sameInput : (NativeGoldPackedZeroFieldInvariant.fieldPhase later.request).pending.input =
      (NativeGoldPackedZeroFieldInvariant.fieldPhase otherLater.request).pending.input)
    (first : ProgramFirstStreamRead.First program world
      (NativeGoldPackedZeroFieldInvariant.fieldPhase later.request).pending.input)
    (fiber : (ReceiptCandidateCompletion.extend (fun candidate => OracleProgram.runPrefix first.position program candidate) other).run =
      (ReceiptCandidateCompletion.extend (fun candidate => OracleProgram.runPrefix first.position program candidate) world).run)
    (safe : ¬ ProgramReceiptCoverage.Bad program world)
    (otherSafe : ¬ ProgramReceiptCoverage.Bad program other) :
    left.pair = right.pair ∨ ProgramReceiptCollision.Bad program world := by
  obtain equal | collision := indexed_draw_values_on_fiber program parent otherParent shape otherShape proof otherProof
    fuel otherFuel world other small otherSmall framed otherFramed history otherHistory
    i j otherI otherJ left.draw right.draw later otherLater ordered otherOrdered
    leftAt laterAt rightAt otherLaterAt gap sameInput first fiber safe otherSafe
  · have points : left.challenges = right.challenges := by
      rw [leftRound.values, rightRound.values, equal]
    exact Or.inl (Option.some.inj (leftRound.pair.symm.trans (points.symm ▸ rightRound.pair)))
  · exact Or.inr collision

/-- Matching earlier tail-round positions fix their matrices on the
shared later request's receipt-completed first-read fiber. -/
theorem completed_round_pair_on_fiber {A : Type} (program : OracleProgram.Program A)
    (parent otherParent : Transcript) (shape otherShape : Shape) (proof otherProof : Instance)
    (fuel otherFuel : ℕ) (world other : World)
    (small : NativeGoldSingleZeroFrameBounds.Small shape)
    (otherSmall : NativeGoldSingleZeroFrameBounds.Small otherShape)
    (framed : NativeTranscriptFraming.Framed parent) (otherFramed : NativeTranscriptFraming.Framed otherParent)
    (history : (execute shape proof fuel (initial parent shape proof) world).2.Sublist (OracleProgram.run program world).run.2)
    (otherHistory : (execute otherShape otherProof otherFuel (initial otherParent otherShape otherProof) other).2.Sublist
      (OracleProgram.run program other).run.2)
    (output otherOutput : List Subclaim)
    (finished : (execute shape proof fuel (initial parent shape proof) world).1.inner.control = .finished output)
    (otherFinished : (execute otherShape otherProof otherFuel (initial otherParent otherShape otherProof) other).1.inner.control =
      .finished otherOutput)
    (i j : ℕ) (ordered : i < j) (left right later otherLater : CompletedRound)
    (leftAt : (execute shape proof fuel (initial parent shape proof) world).1.inner.rounds[i]? = some left)
    (laterAt : (execute shape proof fuel (initial parent shape proof) world).1.inner.rounds[j]? = some later)
    (rightAt : (execute otherShape otherProof otherFuel (initial otherParent otherShape otherProof) other).1.inner.rounds[i]? = some right)
    (otherLaterAt : (execute otherShape otherProof otherFuel (initial otherParent otherShape otherProof) other).1.inner.rounds[j]? =
      some otherLater)
    (sameInput : (NativeGoldPackedZeroFieldInvariant.fieldPhase later.draw.request).pending.input =
      (NativeGoldPackedZeroFieldInvariant.fieldPhase otherLater.draw.request).pending.input)
    (first : ProgramFirstStreamRead.First program world
      (NativeGoldPackedZeroFieldInvariant.fieldPhase later.draw.request).pending.input)
    (fiber : (ReceiptCandidateCompletion.extend (fun candidate => OracleProgram.runPrefix first.position program candidate) other).run =
      (ReceiptCandidateCompletion.extend (fun candidate => OracleProgram.runPrefix first.position program candidate) world).run)
    (safe : ¬ ProgramReceiptCoverage.Bad program world)
    (otherSafe : ¬ ProgramReceiptCoverage.Bad program other) :
    left.pair = right.pair ∨ ProgramReceiptCollision.Bad program world := by
  let machine := (execute shape proof fuel (initial parent shape proof) world).1.inner
  let otherMachine := (execute otherShape otherProof otherFuel (initial otherParent otherShape otherProof) other).1.inner
  let offset := machine.draws.length - machine.rounds.length
  let otherOffset := otherMachine.draws.length - otherMachine.rounds.length
  have leftRound := (completed_round parent shape proof fuel world output finished i left leftAt).1
  have rightRound := (completed_round otherParent otherShape otherProof otherFuel other otherOutput
    otherFinished i right rightAt).1
  exact indexed_round_pair_on_fiber program parent otherParent shape otherShape proof otherProof
    fuel otherFuel world other small otherSmall framed otherFramed history otherHistory
    (offset + i) (offset + j) (otherOffset + i) (otherOffset + j) left right later.draw otherLater.draw
    (by omega) (by omega)
    (completed_round_draw_at parent shape proof fuel world output finished i left leftAt)
    (completed_round_draw_at parent shape proof fuel world output finished j later laterAt)
    (completed_round_draw_at otherParent otherShape otherProof otherFuel other otherOutput otherFinished i right rightAt)
    (completed_round_draw_at otherParent otherShape otherProof otherFuel other otherOutput otherFinished j otherLater otherLaterAt)
    leftRound rightRound (by omega) sameInput first fiber safe otherSafe

/-- Receipt replay fixes the entire ordered tail-matrix prefix before
the selected round on the shared first-read fiber. -/
theorem completed_round_prefix_on_fiber {A : Type} (program : OracleProgram.Program A)
    (parent otherParent : Transcript) (shape otherShape : Shape) (proof otherProof : Instance)
    (fuel otherFuel : ℕ) (world other : World)
    (small : NativeGoldSingleZeroFrameBounds.Small shape)
    (otherSmall : NativeGoldSingleZeroFrameBounds.Small otherShape)
    (framed : NativeTranscriptFraming.Framed parent) (otherFramed : NativeTranscriptFraming.Framed otherParent)
    (history : (execute shape proof fuel (initial parent shape proof) world).2.Sublist (OracleProgram.run program world).run.2)
    (otherHistory : (execute otherShape otherProof otherFuel (initial otherParent otherShape otherProof) other).2.Sublist
      (OracleProgram.run program other).run.2)
    (output otherOutput : List Subclaim)
    (finished : (execute shape proof fuel (initial parent shape proof) world).1.inner.control = .finished output)
    (otherFinished : (execute otherShape otherProof otherFuel (initial otherParent otherShape otherProof) other).1.inner.control =
      .finished otherOutput)
    (j : ℕ) (later otherLater : CompletedRound)
    (laterAt : (execute shape proof fuel (initial parent shape proof) world).1.inner.rounds[j]? = some later)
    (otherLaterAt : (execute otherShape otherProof otherFuel (initial otherParent otherShape otherProof) other).1.inner.rounds[j]? =
      some otherLater)
    (sameInput : (NativeGoldPackedZeroFieldInvariant.fieldPhase later.draw.request).pending.input =
      (NativeGoldPackedZeroFieldInvariant.fieldPhase otherLater.draw.request).pending.input)
    (first : ProgramFirstStreamRead.First program world
      (NativeGoldPackedZeroFieldInvariant.fieldPhase later.draw.request).pending.input)
    (fiber : (ReceiptCandidateCompletion.extend (fun candidate => OracleProgram.runPrefix first.position program candidate) other).run =
      (ReceiptCandidateCompletion.extend (fun candidate => OracleProgram.runPrefix first.position program candidate) world).run)
    (safe : ¬ ProgramReceiptCoverage.Bad program world)
    (otherSafe : ¬ ProgramReceiptCoverage.Bad program other) :
    ((execute shape proof fuel (initial parent shape proof) world).1.inner.rounds.take j).map CompletedRound.pair =
      ((execute otherShape otherProof otherFuel (initial otherParent otherShape otherProof) other).1.inner.rounds.take j).map
        CompletedRound.pair ∨ ProgramReceiptCollision.Bad program world := by
  classical
  by_cases collision : ProgramReceiptCollision.Bad program world
  · exact Or.inr collision
  · apply Or.inl
    apply List.ext_getElem?
    intro i
    by_cases earlier : i < j
    · have leftBound := lt_trans earlier (List.getElem?_eq_some_iff.mp laterAt).1
      have rightBound := lt_trans earlier (List.getElem?_eq_some_iff.mp otherLaterAt).1
      have leftAt := List.getElem?_eq_getElem leftBound
      have rightAt := List.getElem?_eq_getElem rightBound
      obtain equal | bad := completed_round_pair_on_fiber program parent otherParent shape otherShape
        proof otherProof fuel otherFuel world other small otherSmall framed otherFramed
        history otherHistory output otherOutput finished otherFinished i j earlier _ _ later otherLater
        leftAt laterAt rightAt otherLaterAt sameInput first fiber safe otherSafe
      · simpa only [List.getElem?_map, List.getElem?_take, earlier, ite_true, leftAt, rightAt,
          Option.map_some, Option.some.injEq] using equal
      · exact False.elim (collision bad)
    · simp only [List.getElem?_map, List.getElem?_take, earlier, ite_false, Option.map_none]

/-- The first reduction draw is one position before the tail, so its
mixing words and matrix are fixed at a matching tail round's read. -/
theorem first_reduction_on_tail_fiber {A : Type} (program : OracleProgram.Program A)
    (parent otherParent : Transcript) (shape otherShape : Shape) (proof otherProof : Instance)
    (fuel otherFuel : ℕ) (world other : World)
    (small : NativeGoldSingleZeroFrameBounds.Small shape)
    (otherSmall : NativeGoldSingleZeroFrameBounds.Small otherShape)
    (framed : NativeTranscriptFraming.Framed parent) (otherFramed : NativeTranscriptFraming.Framed otherParent)
    (history : (execute shape proof fuel (initial parent shape proof) world).2.Sublist (OracleProgram.run program world).run.2)
    (otherHistory : (execute otherShape otherProof otherFuel (initial otherParent otherShape otherProof) other).2.Sublist
      (OracleProgram.run program other).run.2)
    (output otherOutput : List Subclaim)
    (finished : (execute shape proof fuel (initial parent shape proof) world).1.inner.control = .finished output)
    (otherFinished : (execute otherShape otherProof otherFuel (initial otherParent otherShape otherProof) other).1.inner.control =
      .finished otherOutput)
    (j : ℕ) (later otherLater : CompletedRound)
    (laterAt : (execute shape proof fuel (initial parent shape proof) world).1.inner.rounds[j]? = some later)
    (otherLaterAt : (execute otherShape otherProof otherFuel (initial otherParent otherShape otherProof) other).1.inner.rounds[j]? =
      some otherLater)
    (sameInput : (NativeGoldPackedZeroFieldInvariant.fieldPhase later.draw.request).pending.input =
      (NativeGoldPackedZeroFieldInvariant.fieldPhase otherLater.draw.request).pending.input)
    (first : ProgramFirstStreamRead.First program world
      (NativeGoldPackedZeroFieldInvariant.fieldPhase later.draw.request).pending.input)
    (fiber : (ReceiptCandidateCompletion.extend (fun candidate => OracleProgram.runPrefix first.position program candidate) other).run =
      (ReceiptCandidateCompletion.extend (fun candidate => OracleProgram.runPrefix first.position program candidate) world).run)
    (width : shape.width.val = otherShape.width.val)
    (safe : ¬ ProgramReceiptCoverage.Bad program world)
    (otherSafe : ¬ ProgramReceiptCoverage.Bad program other) :
    let machine := (execute shape proof fuel (initial parent shape proof) world).1.inner
    let otherMachine := (execute otherShape otherProof otherFuel (initial otherParent otherShape otherProof) other).1.inner
    (machine.state.firstPair = otherMachine.state.firstPair ∧ machine.state.mixing = otherMachine.state.mixing) ∨
      ProgramReceiptCollision.Bad program world := by
  let machine := (execute shape proof fuel (initial parent shape proof) world).1.inner
  let otherMachine := (execute otherShape otherProof otherFuel (initial otherParent otherShape otherProof) other).1.inner
  let offset := machine.draws.length - machine.rounds.length
  let otherOffset := otherMachine.draws.length - otherMachine.rounds.length
  obtain ⟨left, leftAt, _, leftMix, leftPair⟩ := completed_first_draw_at parent shape proof fuel world output finished
  obtain ⟨right, rightAt, _, rightMix, rightPair⟩ :=
    completed_first_draw_at otherParent otherShape otherProof otherFuel other otherOutput otherFinished
  obtain ⟨_, _, _, _, _, contract, _⟩ := returned parent shape proof fuel world output finished
  obtain ⟨_, _, _, _, _, otherContract, _⟩ :=
    returned otherParent otherShape otherProof otherFuel other otherOutput otherFinished
  have positive : 0 < offset := NativeGoldPackedZeroProgress.draw_offset_positive contract.progress
  have otherPositive : 0 < otherOffset := NativeGoldPackedZeroProgress.draw_offset_positive otherContract.progress
  obtain equal | collision := indexed_draw_values_on_fiber program parent otherParent shape otherShape proof otherProof
    fuel otherFuel world other small otherSmall framed otherFramed history otherHistory
    (offset - 1) (offset + j) (otherOffset - 1) (otherOffset + j) left right later.draw otherLater.draw
    (by omega) (by omega) leftAt
    (completed_round_draw_at parent shape proof fuel world output finished j later laterAt)
    rightAt
    (completed_round_draw_at otherParent otherShape otherProof otherFuel other otherOutput otherFinished j otherLater otherLaterAt)
    (by omega) sameInput first fiber safe otherSafe
  · dsimp only
    apply Or.inl
    constructor
    · rw [← leftPair, ← rightPair, equal, width]
    · rw [leftMix, rightMix, equal, width]
  · exact Or.inr collision

end FormalProof4FHE.HasteBoots.NativeGoldSingleZeroReturned
