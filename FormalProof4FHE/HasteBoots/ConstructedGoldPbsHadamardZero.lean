module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardWork
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardZero
open ConstructedGoldPbsHadamardExposure (execution reader)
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

abbrev before (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix M) := prior.prior.prior

abbrev source (bundle : ClassicalGoldRoleBundle.Bundle) (dummy : Digest) (history : List Observation)
    (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix M) :=
  NativeGoldRelationCandidates.tables (reader bundle dummy) history (before prior).built.context.shape (before prior).prepared.keys.val

theorem bound (memory : M) (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached result)) :
    let before := prior.prior.prior
    Framed before.built.context.parent ∧ before.prepared.parent = NativeGoldRelationPreflight.bindSources before.built.context.parent
      before.built.context.shape before.prepared.keys ∧ Small before.built.context.shape ∧
      TranscriptFrame.Valid ⟨1,NativeRootInputView.relationLabel,NativeGoldRelationPreflight.payload before.built.context.shape before.prepared.keys⟩ := by
  intro before
  obtain ⟨⟨rt,made,incoming⟩,checked⟩ := execution ctx memory world prior _ computed
  have frame := (ConstructedGoldClassicalInitialFrames.initialized (original ctx) memory world prior reached result computed).2.1
  have parent : before.built.context.parent = before.binding.parent :=
    (NativeGoldPbsHadamardContext.construct_spec _ _ _ made).2.2.2.2.2.1.trans incoming
  have shape : before.built.context.shape = goldShape := ConstructedGoldPbsHadamardContract.shape _ _ _ _ _ _ made
  have small : NativeGoldSingleZeroFrameBounds.Small before.built.context.shape := by rw [shape]; unfold NativeGoldSingleZeroFrameBounds.Small; decide +kernel
  have pre := NativeGoldRelationAccepted.source_origin before.built.context ctx.single memory world before.prepared before.machine
    before.claim before.query before.terminal before.progress checked
  have count := ((NativeGoldRelationPreflight.sourceCheck_iff _ _).mp pre.2.1).2.1
  have size : before.prepared.keys.val.length ≤ 2^21 := by rw [←pre.2.2.2.length_eq,count,shape]; decide +kernel
  exact ⟨parent.symm ▸ frame,pre.2.2.1,small,NativeGoldRelationKeyDecoder.frame_valid _ _ small size⟩

theorem zero {A : Type} (memory : M) (outer : Program A)
    (observed : (run (program ctx memory) world).run.2.Sublist (run outer world).run.2)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached result))
    :
    (before prior).machine = (execute (before prior).built.context.shape (before prior).built.context.proof.zero
        (before prior).built.context.zeroFuel (initial (before prior).prepared.parent (before prior).built.context.shape
          (before prior).built.context.proof.zero) world).1 ∧
      (before prior).machine.inner.control = .finished [(before prior).claim] ∧
      Framed (before prior).prepared.parent ∧
      (execute (before prior).built.context.shape (before prior).built.context.proof.zero (before prior).built.context.zeroFuel
        (initial (before prior).prepared.parent (before prior).built.context.shape (before prior).built.context.proof.zero) world).2.Sublist
          (run outer world).run.2 ∧
      Small (before prior).built.context.shape ∧ (before prior).built.context.shape.width.val = 4 ∧
      (before prior).built.context.shape.numVariables.val = 19 ∧ maxArity (before prior).built.context.shape = 2 := by
  obtain ⟨⟨rt,made,_⟩,accepted⟩ := execution ctx memory world prior _ computed
  let p := before prior
  have shape : p.built.context.shape = goldShape := ConstructedGoldPbsHadamardContract.shape _ _ _ _ _ _ made
  obtain ⟨framed,bindingAt,small,valid⟩ := bound memory computed
  obtain ⟨_,_,machineAt,finished,_,_,_⟩ := NativeGoldRelationVerification.program_origin p.built.context ctx.single memory world
    p.prepared p.machine p.claim p.query p.terminal _ accepted
  have boundFrame : Framed p.prepared.parent := by rw [bindingAt]; exact NativeTranscriptFraming.absorb _ framed 1 _ _ valid
  have inside := ConstructedGoldPbsBlindKeyView.relation_observed (original ctx) memory world prior _ computed
  refine ⟨machineAt,finished,boundFrame,?_,small,?_,?_,?_⟩
  · apply List.Sublist.trans _ (inside.trans observed)
    change List.Sublist _ (run (NativeGoldRelationVerification.program p.built.context ctx.single memory) world).run.2
    rw [NativeGoldRelationVerification.program_observations p.built.context ctx.single memory world p.prepared p.machine p.claim p.query p.terminal _ accepted]
    exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
  all_goals rw [show (before prior).built.context.shape = goldShape from shape]; decide +kernel

/-- The decoder returns the bound relation frame on the first-reduction stream input. -/
theorem first_decoded (memory : M)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached result))
    (draw : Draw)
    (member : draw ∈ (execute (before prior).built.context.shape (before prior).built.context.proof.zero (before prior).built.context.zeroFuel
      (initial (before prior).prepared.parent (before prior).built.context.shape (before prior).built.context.proof.zero) world).1.inner.draws)
    (width : ℕ) (purpose : draw.request.purpose = .first width)
    (checked : NativeGoldPackedChecks.checkFirst (before prior).built.context.shape (before prior).built.context.proof.zero.first = true) :
    NativeGoldRelationKeyDecoder.decode (fieldPhase draw.request).pending.input =
      some ((before prior).built.context.shape,contexts (before prior).prepared.keys,roots (before prior).prepared.keys) := by
  obtain ⟨framed,bindingAt,small,valid⟩ := bound memory computed
  refine NativeGoldRelationKeyDecoder.decode_complete (before prior).built.context.parent (fieldPhase draw.request).pending framed _ _ valid ?_
  intro marker named
  rw [← bindingAt]
  exact NativeGoldSingleZeroFirstFixation.first_draw_avoiding (before prior).prepared.parent (before prior).built.context.shape _
    (before prior).built.context.zeroFuel world small checked draw member width purpose marker
    (NativeGoldRelationKeyDecoder.named_zero named)

/-- The decoder returns the bound relation frame on a tail-round stream input. -/
theorem round_decoded (memory : M)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached result))
    (draw : Draw)
    (member : draw ∈ (execute (before prior).built.context.shape (before prior).built.context.proof.zero (before prior).built.context.zeroFuel
      (initial (before prior).prepared.parent (before prior).built.context.shape (before prior).built.context.proof.zero) world).1.inner.draws)
    (width : ℕ) (packet : NativeGoldPackedZeroWire.RoundPacket) (purpose : draw.request.purpose = .round width packet)
    (message : Row) (head : packet.messages.val.head? = some message) (sized : message.val.length ≤ 7176) :
    NativeGoldRelationKeyDecoder.decode (fieldPhase draw.request).pending.input =
      some ((before prior).built.context.shape,contexts (before prior).prepared.keys,roots (before prior).prepared.keys) := by
  obtain ⟨framed,bindingAt,small,valid⟩ := bound memory computed
  refine NativeGoldRelationKeyDecoder.decode_complete (before prior).built.context.parent (fieldPhase draw.request).pending framed _ _ valid ?_
  intro marker named
  rw [← bindingAt]
  exact NativeGoldSingleZeroRoundFixation.round_draw_avoiding (before prior).prepared.parent (before prior).built.context.shape _
    (before prior).built.context.zeroFuel world small draw member width packet purpose message head sized marker
    (NativeGoldRelationKeyDecoder.named_zero named)

/-- The hiding event of the Hadamard ZeroCheck in an ambient
history is a relation-kernel hazard of the ambient program or one of its
non-root reference events. -/
theorem hiding_event {A : Type} (memory : M) (outer : Program A)
    (observed : (run (program ctx memory) world).run.2.Sublist (run outer world).run.2)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached result))
    (info : NativeGoldPackedZeroPreflight.Info) (admitted : Admitted (before prior).built.context.shape)
    (draw : Draw) (first : Pair) (claim : List GoldWord) (points : List (List GoldWord))
    (facts : NativeGoldSingleFirstData.Facts world (before prior).built.context.shape (before prior).built.context.proof.zero
      (before prior).machine.inner draw first claim points)
    (count : (before prior).built.context.proof.zero.first.val.length = (before prior).built.context.shape.width.val)
    (widths : ∀ message ∈ (before prior).built.context.proof.zero.first.val, message.val.length = info.degree+1)
    (hidden : NativeGoldSingleZeroRecovery.FirstHiding world (before prior).built.context.shape (before prior).built.context.proof.zero
      (before prior).machine.inner info admitted draw first claim points facts count widths (source ctx.bundle dummy (run outer world).run.2 prior)) :
    (∃ position, NativeGoldRelationHidingKernel.Hazard outer (NativeGoldRelationCandidates.keyed (reader ctx.bundle dummy))
        ConstructedGoldPbsHidingKernel.rate position world) ∨ GlobalReferenceBad.OtherBad outer world := by
  by_cases coverage : ProgramReceiptCoverage.Bad outer world
  · exact Or.inr (Or.inr (Or.inr (Or.inl coverage)))
  by_cases collision : ProgramReceiptCollision.Bad outer world
  · exact Or.inr (Or.inr (Or.inr (Or.inr collision)))
  left
  obtain ⟨machineAt,finished,framed,history,small,width,vars,arityAt⟩ := zero memory outer observed computed
  generalize (before prior).machine = machine at machineAt finished facts hidden
  subst machineAt
  have requested : draw.request.count.val = 20 := by rw [facts.requested,width]
  have logged := (NativeGoldSingleZeroFieldInvariant.initialized_history world (before prior).prepared.parent
    (before prior).built.context.shape (before prior).built.context.proof.zero (before prior).built.context.zeroFuel).1 draw facts.member
  obtain ⟨read⟩ := NativeFieldCollectorLogs.first outer (NativeFieldCollectorLogs.mono logged.1 history) facts.completed.2.1
    (by omega) (by decide +kernel)
  obtain ⟨_,_,begun,_⟩ := NativeGoldSingleZeroReturned.returned (before prior).prepared.parent (before prior).built.context.shape
    (before prior).built.context.proof.zero (before prior).built.context.zeroFuel world [(before prior).claim] finished
  have checked := (NativeGoldSingleZeroWire.begin_spec _ _ _ _ _ begun).2.1
  obtain ⟨degree,validated,_,rowsAt⟩ := NativeGoldPackedChecks.first_checked (before prior).built.context.shape
    (before prior).built.context.proof.zero.first checked
  have degreeAt : degree = 14 := by
    have formula := ((NativeGoldPackedShape.validate_iff (before prior).built.context.shape degree).mp validated).2
    rw [formula]
    unfold NativeGoldPackedShape.roundDegree
    rw [width,arityAt]
  obtain ⟨message,inside⟩ := List.exists_mem_of_length_pos (l := (before prior).built.context.proof.zero.first.val) (by
    rw [count,width]
    decide)
  have exact : info.degree = 14 := by
    have sent := widths message inside
    have native := (rowsAt message inside).1
    omega
  have decoded := first_decoded memory computed draw facts.member _ facts.purpose checked
  have listed := ConstructedGoldPbsHadamardExposure.member ctx.bundle dummy outer world _ read _ decoded
  simp only [NativeGoldRelationKeyDecoder.sources_keys] at listed
  obtain ⟨component,nonzero,_,degrees,hides⟩ := hidden
  exact ⟨read.position,⟨(before prior).built.context.shape,source ctx.bundle dummy (run outer world).run.2 prior⟩,⟨{
    parent := (before prior).prepared.parent
    proof := (before prior).built.context.proof.zero
    fuel := (before prior).built.context.zeroFuel
    output := [(before prior).claim]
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

/-- The tail-round root event of the Hadamard ZeroCheck in an
ambient history is a relation-kernel hazard of the ambient program or one of
its non-root reference events. -/
theorem tail_event {A : Type} (memory : M) (outer : Program A)
    (observed : (run (program ctx memory) world).run.2.Sublist (run outer world).run.2)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached result))
    (info : NativeGoldPackedZeroPreflight.Info) (admitted : Admitted (before prior).built.context.shape)
    (draw : Draw) (first : Pair) (claim : List GoldWord) (points : List (List GoldWord))
    (facts : NativeGoldSingleFirstData.Facts world (before prior).built.context.shape (before prior).built.context.proof.zero
      (before prior).machine.inner draw first claim points)
    (failed : NativeGoldSingleTailRecovery.RootEvent world (before prior).built.context.shape (before prior).built.context.proof.zero
      (before prior).machine.inner info admitted
      (NativeGoldSingleFirstTailSource.reduced world (before prior).built.context.shape (before prior).built.context.proof.zero
        (before prior).machine.inner draw first claim points facts (source ctx.bundle dummy (run outer world).run.2 prior))) :
    (∃ position, NativeGoldRelationTailKernel.Hazard outer (NativeGoldRelationCandidates.keyed (reader ctx.bundle dummy)) 18
        ConstructedGoldPbsTailKernel.roundRate position world) ∨ GlobalReferenceBad.OtherBad outer world := by
  by_cases coverage : ProgramReceiptCoverage.Bad outer world
  · exact Or.inr (Or.inr (Or.inr (Or.inl coverage)))
  by_cases collision : ProgramReceiptCollision.Bad outer world
  · exact Or.inr (Or.inr (Or.inr (Or.inr collision)))
  left
  obtain ⟨machineAt,finished,framed,history,small,width,vars,arityAt⟩ := zero memory outer observed computed
  generalize (before prior).machine = machine at machineAt finished facts failed
  subst machineAt
  obtain ⟨front,entry,later,ordered,_,message,previous,next,roundFacts,messageSize,_,nonzero,bounded,_,roots⟩ := failed
  have found : (execute (before prior).built.context.shape (before prior).built.context.proof.zero (before prior).built.context.zeroFuel
      (initial (before prior).prepared.parent (before prior).built.context.shape (before prior).built.context.proof.zero) world).1.inner.rounds[front.length]? =
      some entry := by
    rw [ordered]
    simp
  obtain ⟨read⟩ := NativeGoldSingleZeroReturned.completed_round_first_read outer (before prior).prepared.parent
    (before prior).built.context.shape (before prior).built.context.proof.zero (before prior).built.context.zeroFuel world [(before prior).claim]
    finished front.length entry found (by rw [width]; decide) history
  obtain ⟨round,_,_⟩ := NativeGoldSingleZeroReturned.completed_round _ _ _ _ world [(before prior).claim] finished front.length
    entry found
  have member := List.mem_of_getElem? (NativeGoldSingleZeroRoundFixation.round_at _ _ _ _ world [(before prior).claim] finished
    front.length entry found)
  have sized : message.val.length ≤ 22 := by
    have bound := NativeGoldSingleZeroRoundFixation.message_length_le _ _ _ _ world [(before prior).claim] finished front.length
      entry message previous next roundFacts 2 arityAt.le
    rw [width] at bound
    exact bound
  have head : entry.packet.messages.val.head? = some message := by
    rw [roundFacts.packet]
    rfl
  have decoded := round_decoded memory computed entry.draw member _ _ round.purpose message head
    (sized.trans (by decide))
  have listed := ConstructedGoldPbsHadamardExposure.member ctx.bundle dummy outer world _ read _ decoded
  simp only [NativeGoldRelationKeyDecoder.sources_keys] at listed
  exact ⟨read.position,⟨(before prior).built.context.shape,source ctx.bundle dummy (run outer world).run.2 prior⟩,front.length,⟨{
    parent := (before prior).prepared.parent
    proof := (before prior).built.context.proof.zero
    fuel := (before prior).built.context.zeroFuel
    output := [(before prior).claim]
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
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardZero
