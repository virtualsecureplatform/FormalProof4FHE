module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsMonomialEquality
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsMonomialZero
open ConstructedGoldPbsMonomialPublicSource (shape factors)
open ConstructedGoldClassicalStandardEntry (original program)
open ConstructedGoldPbsHadamardContract (goldShape)
open NativeGoldRelationPreflight (contexts roots)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work)
open NativeGoldRelationOpenings (Progress)
open NativeGoldSingleZeroVerifier (execute initial)
open NativeGoldSingleZeroFrameBounds (Small)
open NativeGoldPackedShape (Admitted maxArity)
open NativeGoldPackedZeroVerifier (Draw CompletedRound)
open NativeGoldPackedZeroWire (Row)
open NativeGoldPackedZeroFieldInvariant (fieldPhase)
open NativeGoldCoefficientsQuery (Pair)
open NativeFieldRepresentation (GoldWord)
open NativeFields (Goldilocks)
open NativeTranscriptFraming (Framed)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open InputIndexedOracle (Input World)
open OracleProgram (Program run runPrefix)
noncomputable section


variable {M : Type} {ctx : ConstructedGoldClassicalStandardEntry.Context M}
  {prior : ConstructedGoldClassicalKeySwitchEntry.Prefix M} {world : World} {dummy : Digest}
  {reached : Reached M} {result : NativeGoldKeySwitchExtraction.Outcome M}

theorem hiding_event {A : Type} (memory : M) (outer : Program A)
    (observed : (run (program ctx memory) world).run.2.Sublist (run outer world).run.2)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached result))
    (rotations : ∀ r ∈ prior.context.plan.rotations, r.val < 2048)
    (info : NativeGoldPackedZeroPreflight.Info) (admitted : Admitted shape)
    (draw : Draw) (first : Pair) (claim : List GoldWord) (points : List (List GoldWord))
    (facts : NativeGoldSingleFirstData.Facts world shape prior.context.proof.product
      prior.work.machine.inner draw first claim points)
    (count : prior.context.proof.product.first.val.length = shape.width.val)
    (widths : ∀ message ∈ prior.context.proof.product.first.val, message.val.length = info.degree+1)
    (hidden : NativeGoldSingleZeroRecovery.FirstHiding world shape prior.context.proof.product
      prior.work.machine.inner info admitted draw first claim points facts count widths (factors (ConstructedGoldPbsBlindSplit.tables dummy world (run outer world).run.2 ctx) (NativeGoldMonomialPublicFold.word prior.context.plan rotations (ConstructedGoldPbsIncrementSplit.nttRoot ctx.runtime.tables)))) :
    (∃ position, NativeGoldRelationHidingKernel.Hazard outer (NativeGoldMonomialCandidates.candidates ctx.bundle dummy)
        ConstructedGoldPbsHidingKernel.rate position world) ∨ GlobalReferenceBad.OtherBad outer world := by
  by_cases coverage : ProgramReceiptCoverage.Bad outer world
  · exact Or.inr (Or.inr (Or.inr (Or.inl coverage)))
  by_cases collision : ProgramReceiptCollision.Bad outer world
  · exact Or.inr (Or.inr (Or.inr (Or.inr collision)))
  left
  obtain ⟨_,machineAt,doneAt,logsAt⟩ := ConstructedGoldPbsMonomialEquality.execution ctx memory world prior _ computed
  have finished : prior.work.machine.inner.control = .finished [prior.work.claim] := machineAt.symm ▸ doneAt
  have history := logsAt.trans observed
  have framed := (ConstructedGoldPbsMonomialCandidateSource.sources ctx memory world prior reached result computed dummy).2.2.2.1
  have small : Small shape := by unfold NativeGoldSingleZeroFrameBounds.Small; decide +kernel
  have width : shape.width.val = 4 := rfl
  have vars : shape.numVariables.val = 19 := rfl
  have arityAt : maxArity shape = 2 := by decide +kernel
  generalize prior.work.machine = machine at machineAt finished facts hidden
  subst machineAt
  have requested : draw.request.count.val = 20 := by rw [facts.requested,width]
  have logged := (NativeGoldSingleZeroFieldInvariant.initialized_history world prior.work.ntt.parent
    shape prior.context.proof.product prior.context.zeroFuel).1 draw facts.member
  obtain ⟨read⟩ := NativeFieldCollectorLogs.first outer (NativeFieldCollectorLogs.mono logged.1 history) facts.completed.2.1
    (by omega) (by decide +kernel)
  obtain ⟨_,_,begun,_⟩ := NativeGoldSingleZeroReturned.returned prior.work.ntt.parent shape
    prior.context.proof.product prior.context.zeroFuel world [prior.work.claim] finished
  have checked := (NativeGoldSingleZeroWire.begin_spec _ _ _ _ _ begun).2.1
  obtain ⟨degree,validated,_,rowsAt⟩ := NativeGoldPackedChecks.first_checked shape
    prior.context.proof.product.first checked
  have degreeAt : degree = 14 := by
    have formula := ((NativeGoldPackedShape.validate_iff shape degree).mp validated).2
    rw [formula]
    unfold NativeGoldPackedShape.roundDegree
    rw [width,arityAt]
  obtain ⟨message,inside⟩ := List.exists_mem_of_length_pos (l := prior.context.proof.product.first.val) (by
    rw [count,width]
    decide)
  have exact : info.degree = 14 := by
    have sent := widths message inside
    have native := (rowsAt message inside).1
    omega
  have ext := NativeGoldSingleZeroTranscriptExtension.draw_request_pending_extension _ _ _ _ world small draw facts.member
  have listed := ConstructedGoldPbsMonomialCandidateSource.canonical_member ctx memory world prior reached result computed dummy outer _ ext read rotations
  obtain ⟨component,nonzero,_,degrees,hides⟩ := hidden
  exact ⟨read.position,⟨shape,factors (ConstructedGoldPbsBlindSplit.tables dummy world (run outer world).run.2 ctx) (NativeGoldMonomialPublicFold.word prior.context.plan rotations (ConstructedGoldPbsIncrementSplit.nttRoot ctx.runtime.tables))⟩,⟨{
    parent := prior.work.ntt.parent
    proof := prior.context.proof.product
    fuel := prior.context.zeroFuel
    output := [prior.work.claim]
    finished := finished
    framed := framed
    small := small
    positive := by rw [width]; decide
    history := history
    draw := draw
    first := first
    claim := claim
    points := points
    facts := facts
    read := read
    atPosition := rfl
    listed := listed
    degree := info.degree
    count := count
    widths := widths
    charge := by
      rw [exact,width]
      exact le_of_eq (by norm_num [ConstructedGoldPbsHidingKernel.rate])
    admitted := admitted
    nonzero := ⟨component,nonzero⟩
    bounded := degrees
    hides := hides
    safe := coverage
    collisionSafe := collision }⟩⟩

/-- The tail-round root event of the monomial ZeroCheck in an
ambient history is a relation-kernel hazard of the ambient program or one of
its non-root reference events. -/
theorem tail_event {A : Type} (memory : M) (outer : Program A)
    (observed : (run (program ctx memory) world).run.2.Sublist (run outer world).run.2)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached result))
    (rotations : ∀ r ∈ prior.context.plan.rotations, r.val < 2048)
    (info : NativeGoldPackedZeroPreflight.Info) (admitted : Admitted shape)
    (draw : Draw) (first : Pair) (claim : List GoldWord) (points : List (List GoldWord))
    (facts : NativeGoldSingleFirstData.Facts world shape prior.context.proof.product
      prior.work.machine.inner draw first claim points)
    (failed : NativeGoldSingleTailRecovery.RootEvent world shape prior.context.proof.product
      prior.work.machine.inner info admitted
      (NativeGoldSingleFirstTailSource.reduced world shape prior.context.proof.product
        prior.work.machine.inner draw first claim points facts (factors (ConstructedGoldPbsBlindSplit.tables dummy world (run outer world).run.2 ctx) (NativeGoldMonomialPublicFold.word prior.context.plan rotations (ConstructedGoldPbsIncrementSplit.nttRoot ctx.runtime.tables))))) :
    (∃ position, NativeGoldRelationTailKernel.Hazard outer (NativeGoldMonomialCandidates.candidates ctx.bundle dummy) 18
        ConstructedGoldPbsTailKernel.roundRate position world) ∨ GlobalReferenceBad.OtherBad outer world := by
  by_cases coverage : ProgramReceiptCoverage.Bad outer world
  · exact Or.inr (Or.inr (Or.inr (Or.inl coverage)))
  by_cases collision : ProgramReceiptCollision.Bad outer world
  · exact Or.inr (Or.inr (Or.inr (Or.inr collision)))
  left
  obtain ⟨_,machineAt,doneAt,logsAt⟩ := ConstructedGoldPbsMonomialEquality.execution ctx memory world prior _ computed
  have finished : prior.work.machine.inner.control = .finished [prior.work.claim] := machineAt.symm ▸ doneAt
  have history := logsAt.trans observed
  have framed := (ConstructedGoldPbsMonomialCandidateSource.sources ctx memory world prior reached result computed dummy).2.2.2.1
  have small : Small shape := by unfold NativeGoldSingleZeroFrameBounds.Small; decide +kernel
  have width : shape.width.val = 4 := rfl
  have vars : shape.numVariables.val = 19 := rfl
  have arityAt : maxArity shape = 2 := by decide +kernel
  generalize prior.work.machine = machine at machineAt finished facts failed
  subst machineAt
  obtain ⟨front,entry,later,ordered,_,message,previous,next,roundFacts,messageSize,_,nonzero,bounded,_,roots⟩ := failed
  have found : (execute shape prior.context.proof.product prior.context.zeroFuel
      (initial prior.work.ntt.parent shape prior.context.proof.product) world).1.inner.rounds[front.length]? =
      some entry := by
    rw [ordered]
    simp
  obtain ⟨read⟩ := NativeGoldSingleZeroReturned.completed_round_first_read outer prior.work.ntt.parent
    shape prior.context.proof.product prior.context.zeroFuel world [prior.work.claim]
    finished front.length entry found (by rw [width]; decide) history
  obtain ⟨round,_,_⟩ := NativeGoldSingleZeroReturned.completed_round _ _ _ _ world [prior.work.claim] finished front.length
    entry found
  have member := List.mem_of_getElem? (NativeGoldSingleZeroRoundFixation.round_at _ _ _ _ world [prior.work.claim] finished
    front.length entry found)
  have sized : message.val.length ≤ 22 := by
    have bound := NativeGoldSingleZeroRoundFixation.message_length_le _ _ _ _ world [prior.work.claim] finished front.length
      entry message previous next roundFacts 2 arityAt.le
    rw [width] at bound
    exact bound
  have ext := NativeGoldSingleZeroTranscriptExtension.draw_request_pending_extension _ _ _ _ world small entry.draw member
  have listed := ConstructedGoldPbsMonomialCandidateSource.canonical_member ctx memory world prior reached result computed dummy outer _ ext read rotations
  exact ⟨read.position,⟨shape,factors (ConstructedGoldPbsBlindSplit.tables dummy world (run outer world).run.2 ctx) (NativeGoldMonomialPublicFold.word prior.context.plan rotations (ConstructedGoldPbsIncrementSplit.nttRoot ctx.runtime.tables))⟩,front.length,⟨{
    parent := prior.work.ntt.parent
    proof := prior.context.proof.product
    fuel := prior.context.zeroFuel
    output := [prior.work.claim]
    finished := finished
    framed := framed
    small := small
    inRange := by rw [vars]
    history := history
    draw := draw
    first := first
    claim := claim
    points := points
    facts := facts
    front := front
    entry := entry
    later := later
    ordered := ordered
    atRound := rfl
    message := message
    prior := previous
    next := next
    roundFacts := roundFacts
    read := read
    atPosition := rfl
    listed := listed
    degree := info.tailDegree
    messageSize := messageSize
    charge := by
      rw [width]
      exact pow_le_pow_left₀ zero_le (ENNReal.div_le_div_right (by exact_mod_cast (show info.tailDegree ≤ 21 by omega)) _) 4
    admitted := admitted
    nonzero := nonzero
    bounded := bounded
    roots := roots
    safe := coverage
    collisionSafe := collision }⟩⟩


end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsMonomialZero
