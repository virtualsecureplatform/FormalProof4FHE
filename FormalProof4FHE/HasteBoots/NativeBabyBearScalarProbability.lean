module

public import FormalProof4FHE.HasteBoots.NativeBabyBearScalarMeaning
public import FormalProof4FHE.HasteBoots.NativeFieldVectorLaw
public import FormalProof4FHE.HasteBoots.FactorPosteriorMismatch
public import FormalProof4FHE.HasteBoots.NativeBabyBearScalarKey
public import FormalProof4FHE.HasteBoots.ParentFactorFiber

@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeBabyBearScalarProbability

open InputIndexedOracle (Input World law)
open NativeRootMessage (Digest)
open NativeTranscript (Transcript)
open NativeFields (babyBearModulus)
open NativeExtensionFields (BabyBear6 babyBearBasis babyBear_card)
open MeasureTheory ProbabilityTheory OracleSpec OracleComp
open scoped Classical

noncomputable section

/-- The parent completion recognizer cannot interpret the scalar field
header as a fork seed request. -/
theorem parent_rejects_scalar_key (input : Input) (view : NativeBabyBearScalarKey.View)
    (parsed : NativeBabyBearScalarKey.parse input = some view) :
    NativeParentInputView.parseParent input = none := by
  obtain ⟨encoded, valid⟩ := NativeBabyBearScalarKey.parse_sound input view parsed
  rw [encoded, NativeParentInputView.parseParent, TranscriptFrame.decodeAll_encodeMany _ valid, Option.bind_some]
  have apart : ¬ NativeParentInputView.isSeedFrames view.frames := by
    simp only [NativeParentInputView.isSeedFrames, NativeBabyBearScalarKey.View.frames,
      List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      NativeBabyBearScalarKey.fieldFrame]
    decide
  exact ite_eq_right apart

/-- Completing the named parent seeds and receipt digests preserves the
freshness of the actual first scalar challenge stream. -/
theorem unseen_completed_first {A : Type} (program : OracleProgram.Program A)
    (world : World) (input : Input) (view : NativeBabyBearScalarKey.View)
    (parsed : NativeBabyBearScalarKey.parse input = some view)
    (first : ProgramFirstStreamRead.First program world input) :
    CausalStreamExposure.seen
      (ParentFactorFiber.extend (OracleProgram.runPrefix first.position program) world).run.2 input = false := by
  let past := OracleProgram.runPrefix first.position program
  have parentFresh := ParentSeedCompletion.unseen past world input first.fresh (parent_rejects_scalar_key input view parsed)
  apply ReceiptCandidateCompletion.unseen_extended (ParentSeedCompletion.extend past) world input parentFresh
  intro raw _
  rw [(NativeBabyBearScalarKey.parse_sound input view parsed).1]
  exact NativeTranscript.receipt_not_frame_stream raw view.frames

theorem fresh_completed_first {A : Type} (program : OracleProgram.Program A)
    (world : World) (input : Input) (view : NativeBabyBearScalarKey.View)
    (parsed : NativeBabyBearScalarKey.parse input = some view)
    (first : ProgramFirstStreamRead.First program world input) (offset : ℕ) :
    FreshShakeTail.Fresh (NativeShakeKernel.observed
      (ParentFactorFiber.extend (OracleProgram.runPrefix first.position program) world).run.2 world) input offset :=
  FreshShakeTail.observed_fresh _ world input offset (fun position _ =>
    CausalStreamExposure.unseen_coordinates _ _ (unseen_completed_first program world input view parsed first) position)

theorem block_law_completed_first {A : Type} (program : OracleProgram.Program A)
    (world : World) (input : Input) (view : NativeBabyBearScalarKey.View)
    (parsed : NativeBabyBearScalarKey.parse input = some view)
    (first : ProgramFirstStreamRead.First program world input) (offset count : ℕ) :
    let past := OracleProgram.runPrefix first.position program
    (law[|{other | (ParentFactorFiber.extend past other).run = (ParentFactorFiber.extend past world).run}]).map
      (fun other => InputIndexedOracle.block other input offset count) =
      uniformOn (Set.univ : Set (Fin count → InputIndexedOracle.Byte)) := by
  dsimp only
  rw [ObservationReplay.fiber_eq_assignment (ParentFactorFiber.replay (OracleProgram.prefix_replay first.position program)) world]
  exact CachedOracleResponse.fresh_response _ _
    (CachedOracleResponse.shakeCoordinates input offset count)
    (CachedOracleResponse.shake_distinct _ offset count)
    (fun position => by simpa only [CachedOracleResponse.shakeCoordinates] using
      (CausalStreamExposure.unseen_coordinates _ _ (unseen_completed_first program world input view parsed first)
        (offset + position.val)))

theorem uniform_hit (roots : Finset BabyBear6) :
    Pr{let value ← $ᵗ (Fin 6 → ZMod babyBearModulus)}[babyBearBasis.equivFun.symm value ∈ roots] =
      (roots.card : ENNReal) / (babyBearModulus ^ 6 : ℕ) := by
  have same : Finset.univ.filter (fun value : Fin 6 → ZMod babyBearModulus =>
      babyBearBasis.equivFun.symm value ∈ roots) =
      roots.map babyBearBasis.equivFun.toEquiv.toEmbedding := by
    ext value
    simp
  rw [SampleableType.prEvent_uniformSample, same, Finset.card_map,
    Fintype.card_congr babyBearBasis.equivFun.symm.toEquiv, babyBear_card]

/-- A completed native scalar request returns the basis image of exactly the
six coefficients used by the conditional collector law. -/
theorem finished_values (fuel : ℕ) (bound : Transcript) (label : Input) (world : World)
    (state : NativeFieldVector.State) (out : Transcript)
    (finished : (NativeFieldVector.driveExecute babyBearModulus fuel
      (TypedFieldRequest.beginExecute babyBearModulus 6 31 bound label).1 world).1 = .finished state out) :
    NativeFieldVectorLaw.values babyBearModulus fuel 6
      (TypedFieldRequest.scalarPhase babyBearModulus 6 31 bound label) world =
        some (fun i : Fin 6 => (state.values[i.val]?.getD 0 : ZMod babyBearModulus)) := by
  apply NativeFieldVectorLaw.finished_values babyBearModulus fuel 6
    (NativeExtensionRequest.prepare (TypedFieldRequest.prepare bound .scalar) 6 31) label world state out
  rw [NativeFieldVector.run_request]
  exact finished

def eventualHit (bound : Transcript) (label : Input) (roots : Finset BabyBear6) : Set World :=
  {world | ∃ (fuel : ℕ) (state : NativeFieldVector.State) (out : Transcript),
    (NativeFieldVector.driveExecute babyBearModulus fuel
      (TypedFieldRequest.beginExecute babyBearModulus 6 31 bound label).1 world).1 = .finished state out ∧
    TypedFieldRequest.scalarValue babyBearBasis state.values ∈ roots}

/-- Sampling progress depends on the stream key, consumed bytes, and
accepted coefficients. Finishing a transcript can also use its profile. -/
private def samplingState (state : NativeFieldVector.State) : Input × Input × ℕ × List ℕ :=
  (state.phase.pending.input, state.phase.consumed, state.remaining, state.values)

private theorem samplingState_execute (p fuel : ℕ) (world : World)
    (left right : NativeFieldVector.State) (same : samplingState left = samplingState right) :
    samplingState (NativeFieldVector.execute p fuel left world).1 =
      samplingState (NativeFieldVector.execute p fuel right world).1 := by
  induction fuel generalizing left right with
  | zero => exact same
  | succ fuel ih =>
    have key := congrArg Prod.fst same
    have bytes := congrArg (fun state => state.2.1) same
    have remaining := congrArg (fun state => state.2.2.1) same
    have values := congrArg (fun state => state.2.2.2) same
    change left.phase.pending.input = right.phase.pending.input at key
    change left.phase.consumed = right.phase.consumed at bytes
    change left.remaining = right.remaining at remaining
    change left.values = right.values at values
    by_cases complete : right.remaining = 0
    · simp only [NativeFieldVector.execute, remaining, complete, ite_true]
      exact same
    · have leftPending : left.remaining ≠ 0 := remaining.symm ▸ complete
      rw [NativeFieldVector.execute, NativeFieldVector.execute, ite_eq_right leftPending, ite_eq_right complete]
      apply ih
      rcases left with ⟨⟨⟨leftKey, leftProfile⟩, leftLabel, leftBytes⟩, leftRemaining, leftValues, leftChunks⟩
      rcases right with ⟨⟨⟨rightKey, rightProfile⟩, rightLabel, rightBytes⟩, rightRemaining, rightValues, rightChunks⟩
      change leftKey = rightKey at key
      change leftBytes = rightBytes at bytes
      change leftRemaining = rightRemaining at remaining
      change leftValues = rightValues at values
      subst rightKey rightBytes rightRemaining rightValues
      simp only [CanonicalTranscriptSampler.executePrefix, NativeTranscript.drawField, WriterT.run_mk]
      by_cases accepted : CanonicalTranscriptSampler.candidate p
        (InputIndexedOracle.bytes world leftKey leftBytes.length (CanonicalByteSampler.byteCount p)) < p <;>
        simp [accepted, NativeFieldVector.advance, samplingState, CanonicalTranscriptSampler.completed,
          CanonicalTranscriptSampler.prepend, CanonicalTranscriptSampler.paused]

/-- The eventual hit event depends on the scalar request key and selected
roots. The finishing transcript may differ across executions. -/
theorem eventualHit_eq_of_key (left right : Transcript) (label : Input)
    (same : (TypedFieldRequest.scalarPhase babyBearModulus 6 31 left label).pending.input =
      (TypedFieldRequest.scalarPhase babyBearModulus 6 31 right label).pending.input)
    (roots : Finset BabyBear6) :
    eventualHit left label roots = eventualHit right label roots := by
  have carry (a b : Transcript)
      (key : (TypedFieldRequest.scalarPhase babyBearModulus 6 31 a label).pending.input =
        (TypedFieldRequest.scalarPhase babyBearModulus 6 31 b label).pending.input) (world : World) :
      world ∈ eventualHit a label roots → world ∈ eventualHit b label roots := by
    rintro ⟨fuel, state, out, completed, hit⟩
    let startA := (TypedFieldRequest.beginExecute babyBearModulus 6 31 a label).1
    let startB := (TypedFieldRequest.beginExecute babyBearModulus 6 31 b label).1
    let doneA := (NativeFieldVector.execute babyBearModulus fuel startA world).1
    let doneB := (NativeFieldVector.execute babyBearModulus fuel startB world).1
    have sameStart : samplingState startA = samplingState startB := by
      change ((TypedFieldRequest.scalarPhase babyBearModulus 6 31 a label).pending.input, [], 6, []) =
        ((TypedFieldRequest.scalarPhase babyBearModulus 6 31 b label).pending.input, [], 6, [])
      rw [key]
    have sameDone := samplingState_execute babyBearModulus fuel world startA startB sameStart
    have sameRemaining : doneA.remaining = doneB.remaining := congrArg (fun state => state.2.2.1) sameDone
    have sameValues : doneA.values = doneB.values := congrArg (fun state => state.2.2.2) sameDone
    change (NativeFieldVector.finishExecute world doneA).1 = .finished state out at completed
    unfold NativeFieldVector.finishExecute at completed
    split at completed
    · rename_i ready
      have fields := NativeFieldVector.Status.finished.inj completed
      obtain ⟨fields, _⟩ := fields
      have readyB : doneB.remaining = 0 := sameRemaining.symm.trans ready
      refine ⟨fuel, doneB, (NativeTranscript.finishField world doneB.phase).run.1, ?_, ?_⟩
      · change (NativeFieldVector.finishExecute world doneB).1 = _
        simp only [NativeFieldVector.finishExecute, readyB, ite_true]
      · rw [← sameValues, fields]
        exact hit
    · contradiction
  ext world
  exact ⟨carry left right same world, carry right left same.symm world⟩

/-- The root set is fixed at the retained history. The probability includes
all successful requests, with no bound on the number of rejected candidates. -/
theorem eventual_hit_le {Cfg Payload P : Type} {past : World → NativeTranscript.Execution P}
    (replay : ObservationReplay.Replayable past) (world : World)
    (enc : MerkleOracle.Encoding Input Digest Payload) (dummy : Digest)
    (shape : Cfg → BinaryTree.Skeleton)
    (checkpoint : CheckpointExecution.State (Input := Input) (Digest := Digest) shape)
    (hashStart : checkpoint.hash = JointHashCache.project (past world).run.2)
    (bound : Transcript) (label : Input)
    (fresh : let phase := TypedFieldRequest.scalarPhase babyBearModulus 6 31 bound label
      FreshShakeTail.Fresh (NativeShakeKernel.observed (past world).run.2 world)
        phase.pending.input phase.consumed.length)
    (roots : Finset BabyBear6) :
    (law[|{other | (past other).run = (past world).run}])
      (eventualHit bound label roots) ≤
      (roots.card : ENNReal) / (babyBearModulus ^ 6 : ℕ) := by
  rw [← uniform_hit roots]
  refine (measure_mono ?_).trans (NativeFieldVectorLaw.eventual_le_uniform replay world enc dummy shape
    checkpoint hashStart babyBearModulus (by decide) 6
    (TypedFieldRequest.scalarPhase babyBearModulus 6 31 bound label) fresh
    (fun value => babyBearBasis.equivFun.symm value ∈ roots))
  rintro other ⟨fuel, state, out, completed, hit⟩
  refine ⟨fuel, ?_⟩
  rw [finished_values fuel bound label other state out completed]
  exact hit

/-- A fixed healing set is priced on the same completed history used
to recover the pre-challenge references. The bound includes arbitrary
candidate rejection before the six coefficients are accepted. -/
theorem eventual_hit_le_completed_first {A : Type} (program : OracleProgram.Program A)
    (world : World) (parent : Transcript) (packet : NativeBabyBearScalarKey.Packet)
    (view : NativeBabyBearScalarKey.View)
    (parsed : NativeBabyBearScalarKey.parse (NativeBabyBearScalarKey.phase parent packet).pending.input = some view)
    (first : ProgramFirstStreamRead.First program world (NativeBabyBearScalarKey.phase parent packet).pending.input)
    (dummy : Digest) (roots : Finset BabyBear6) :
    let past := ParentFactorFiber.extend (OracleProgram.runPrefix first.position program)
    let bound := NativeTranscript.appendBytes parent NativeScalarBatchWire.roundLabel
      (NativeBabyBearScalarBatch.roundBytes packet.1 packet.2)
    (law[|{other | (past other).run = (past world).run}])
      (eventualHit bound NativeScalarBatchWire.challengeLabel roots) ≤
      (roots.card : ENNReal) / (babyBearModulus ^ 6 : ℕ) := by
  let past := ParentFactorFiber.extend (OracleProgram.runPrefix first.position program)
  let checkpoint := { CheckpointExecution.empty NativeMerkleShapeFamily.shape with
    hash := JointHashCache.project (past world).run.2 }
  exact eventual_hit_le (ParentFactorFiber.replay (OracleProgram.prefix_replay first.position program))
    world NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape checkpoint rfl _ _
    (fresh_completed_first program world _ view parsed first _) roots

open NativeBabyBearScalarMeaning (healingRoots healingRoots_card)
open NativeBabyBearScalarBatch (Message roundBytes)
open NativeScalarBatchWire (roundLabel challengeLabel)
open NativeUsizeMessage (Usize)

/-- Conditional bound for the root set determined by a particular retained
round packet, running claims and honest polynomials. -/
theorem eventual_healing_le {Cfg Payload P : Type} {past : World → NativeTranscript.Execution P}
    (replay : ObservationReplay.Replayable past) (world : World)
    (enc : MerkleOracle.Encoding Input Digest Payload) (dummy : Digest)
    (shape : Cfg → BinaryTree.Skeleton)
    (checkpoint : CheckpointExecution.State (Input := Input) (Digest := Digest) shape)
    (hashStart : checkpoint.hash = JointHashCache.project (past world).run.2)
    (parent : Transcript) (index : Usize) (packet : NativePrefixCodec.Vector Message)
    (fresh : let bound := NativeTranscript.appendBytes parent roundLabel (roundBytes index packet)
      let phase := TypedFieldRequest.scalarPhase babyBearModulus 6 31 bound challengeLabel
      FreshShakeTail.Fresh (NativeShakeKernel.observed (past world).run.2 world)
        phase.pending.input phase.consumed.length)
    (degrees : List ℕ) (claims : List BabyBear6) (honest : List (Polynomial BabyBear6)) :
    let bound := NativeTranscript.appendBytes parent roundLabel (roundBytes index packet)
    (law[|{other | (past other).run = (past world).run}])
      (eventualHit bound challengeLabel (healingRoots degrees packet.val claims honest)) ≤
      ((degrees.foldr max 0 : ℕ) : ENNReal) / (babyBearModulus ^ 6 : ℕ) := by
  dsimp only
  exact (eventual_hit_le replay world enc dummy shape checkpoint hashStart _ challengeLabel fresh _).trans
    (ENNReal.div_le_div_right (Nat.cast_le.mpr (healingRoots_card degrees packet.val claims honest)) _)

open OracleProgram (run)
open NativeBabyBearScalarBatch (Statement Proof Terminal preflight roundMessages roundStep)
open NativeBabyBearScalarMeaning (HonestRound checkedRoundStep_meaning)

/-- In the posterior of a retained execution, test the actual next round
using the running claims returned by that execution. The projection can
recover those claims from a larger history that includes attacker work. -/
theorem correcting_round_le {Cfg Payload P : Type} {past : World → NativeTranscript.Execution P}
    (replay : ObservationReplay.Replayable past) (world : World)
    (enc : MerkleOracle.Encoding Input Digest Payload) (dummy : Digest)
    (shape : Cfg → BinaryTree.Skeleton)
    (checkpoint : CheckpointExecution.State (Input := Input) (Digest := Digest) shape)
    (hashStart : checkpoint.hash = JointHashCache.project (past world).run.2)
    (select : P → Option Terminal) (prior : Terminal) (retained : select (past world).run.1 = some prior)
    (statement : Statement) (proof : Proof) (prechecked : preflight statement proof = true)
    (index : Usize) (packet : NativePrefixCodec.Vector Message)
    (packetFound : roundMessages index proof = some packet)
    (truth : List BabyBear6 → List BabyBear6) (honest : List (Polynomial BabyBear6))
    (truthful : ∀ challenge, HonestRound challenge (statement.infos.val.map fun info => info.maxMultiplicands.val)
      honest (truth prior.point) (truth (prior.point ++ [challenge])))
    (wrong : prior.expected ≠ truth prior.point)
    (fresh : let bound := NativeTranscript.appendBytes prior.transcript roundLabel (roundBytes index packet)
      let phase := TypedFieldRequest.scalarPhase babyBearModulus 6 31 bound challengeLabel
      FreshShakeTail.Fresh (NativeShakeKernel.observed (past world).run.2 world)
        phase.pending.input phase.consumed.length) :
    (law[|{other | (past other).run = (past world).run}])
      {other | ∃ (before after : Terminal) (fuel : ℕ),
        select (past other).run.1 = some before ∧
        (run (roundStep proof fuel index.val before) other).run.1 = some after ∧
        after.expected = truth after.point} ≤
      (((statement.infos.val.map fun info => info.maxMultiplicands.val).foldr max 0 : ℕ) : ENNReal) /
        (babyBearModulus ^ 6 : ℕ) := by
  let fiber : Set World := {other | (past other).run = (past world).run}
  let degrees := statement.infos.val.map fun info => info.maxMultiplicands.val
  let bound := NativeTranscript.appendBytes prior.transcript roundLabel (roundBytes index packet)
  refine le_trans (b := (law[|fiber]) (eventualHit bound challengeLabel
    (healingRoots degrees packet.val prior.expected honest))) ?_
    (eventual_healing_le replay world enc dummy shape checkpoint hashStart prior.transcript index packet
      fresh degrees prior.expected honest)
  apply FactorPosteriorMismatch.conditional_mono replay world
  rintro other same ⟨before, after, fuel, selected, accepted, correct⟩
  have selectedPrior : select (past other).run.1 = some prior :=
    (congrArg (fun result => select result.1) same).trans retained
  cases Option.some.inj (selected.symm.trans selectedPrior)
  obtain ⟨j, messages, state, numbered, found, completed, point, meaning⟩ :=
    checkedRoundStep_meaning statement proof fuel index.val prior after other prechecked accepted
  have sameIndex : j = index := Fin.ext numbered
  subst j
  cases Option.some.inj (found.symm.trans packetFound)
  rw [point] at correct
  exact ⟨fuel, state, after.transcript, completed, meaning.mem_healingRoots (truthful _) wrong correct⟩


/-- Locate the first read in an ambient oracle execution that contains a
successful scalar round, including any earlier attacker reads of the key. -/
theorem first_read_of_checked_round {A : Type} (program : OracleProgram.Program A)
    (world : World) (proof : Proof) (fuel round : ℕ) (before after : Terminal)
    (index : Usize) (packet : NativePrefixCodec.Vector Message)
    (numbered : index.val = round) (selected : roundMessages index proof = some packet)
    (accepted : (run (roundStep proof fuel round before) world).run.1 = some after)
    (embedded : (run (roundStep proof fuel round before) world).run.2.Sublist (run program world).run.2) :
    let bound := NativeTranscript.appendBytes before.transcript roundLabel (roundBytes index packet)
    let phase := TypedFieldRequest.scalarPhase babyBearModulus 6 31 bound challengeLabel
    ∃ first : ProgramFirstStreamRead.First program world phase.pending.input,
      FreshShakeTail.Fresh
        (NativeShakeKernel.observed (OracleProgram.runPrefix first.position program world).run.2 world)
        phase.pending.input phase.consumed.length := by
  dsimp only
  let bound := NativeTranscript.appendBytes before.transcript roundLabel (roundBytes index packet)
  let phase := TypedFieldRequest.scalarPhase babyBearModulus 6 31 bound challengeLabel
  let count := CanonicalByteSampler.byteCount babyBearModulus
  obtain ⟨rest, log⟩ := NativeBabyBearScalarMeaning.roundStep_checked_read proof fuel round before after world index packet numbered
    selected accepted
  have observed : (.output phase.pending.input 0 (InputIndexedOracle.bytes world phase.pending.input 0 count)) ∈
      (run program world).run.2 := by
    apply embedded.subset
    rw [log]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  have positive : InputIndexedOracle.bytes world phase.pending.input 0 count ≠ [] := by
    apply List.length_pos_iff.mp
    rw [InputIndexedOracle.bytes_length]
    decide
  obtain ⟨first⟩ := ProgramFirstStreamRead.of_output program world phase.pending.input 0 _ positive observed
  exact ⟨first, CausalStreamExposure.firstRead_fresh OracleProgramMachine.step
    (OracleProgram.runPrefix first.position program world).run phase.pending.input first.selected world
    phase.consumed.length⟩

/-- Recover the first positive read of the correcting-round key from a
combined log. An attacker read at any offset can be the selected read. -/
theorem first_read_of_round_log {A : Type} (program : OracleProgram.Program A)
    (world : World) (parent : Transcript) (index : Usize) (packet : NativePrefixCodec.Vector Message)
    (earlier later : List NativeTranscript.Observation)
    (located :
      let bound := NativeTranscript.appendBytes parent roundLabel (roundBytes index packet)
      let phase := TypedFieldRequest.scalarPhase babyBearModulus 6 31 bound challengeLabel
      (run program world).run.2 =
        earlier ++ [.start phase.pending.input,
          .output phase.pending.input 0
            (InputIndexedOracle.bytes world phase.pending.input 0 (CanonicalByteSampler.byteCount babyBearModulus))] ++ later) :
    let bound := NativeTranscript.appendBytes parent roundLabel (roundBytes index packet)
    let phase := TypedFieldRequest.scalarPhase babyBearModulus 6 31 bound challengeLabel
    ∃ first : ProgramFirstStreamRead.First program world phase.pending.input,
      first.position ≤ earlier.length + 1 ∧
      FreshShakeTail.Fresh
        (NativeShakeKernel.observed (OracleProgram.runPrefix first.position program world).run.2 world)
        phase.pending.input phase.consumed.length := by
  let bound := NativeTranscript.appendBytes parent roundLabel (roundBytes index packet)
  let phase := TypedFieldRequest.scalarPhase babyBearModulus 6 31 bound challengeLabel
  let count := CanonicalByteSampler.byteCount babyBearModulus
  let output := NativeTranscript.Observation.output phase.pending.input 0
    (InputIndexedOracle.bytes world phase.pending.input 0 count)
  change (run program world).run.2 = earlier ++ [.start phase.pending.input, output] ++ later at located
  have atRead : (run program world).run.2[earlier.length + 1]? = some output := by
    rw [located, List.append_assoc, List.getElem?_append_right (by omega)]
    simp only [Nat.add_sub_cancel_left]
    rfl
  have positive : InputIndexedOracle.bytes world phase.pending.input 0 count ≠ [] := by
    apply List.length_pos_iff.mp
    rw [InputIndexedOracle.bytes_length]
    decide
  obtain ⟨first⟩ := ProgramFirstStreamRead.of_output program world phase.pending.input 0 _
    positive (List.mem_of_getElem? atRead)
  refine ⟨first, ?_, CausalStreamExposure.firstRead_fresh OracleProgramMachine.step
    (OracleProgram.runPrefix first.position program world).run phase.pending.input first.selected world
    phase.consumed.length⟩
  by_contra! tooLate
  have inPast := atRead
  have inPrefix : ((run program world).run.2.take first.position)[earlier.length + 1]? = some output := by
    rw [List.getElem?_take_of_lt tooLate]
    exact inPast
  have seen : CausalStreamExposure.seen (OracleProgram.runPrefix first.position program world).run.2
      phase.pending.input = true := by
    rw [first.history]
    apply List.any_eq_true.mpr
    refine ⟨output, List.mem_of_getElem? inPrefix, ?_⟩
    simp only [output, CausalStreamExposure.touches, decide_eq_true_eq, true_and]
    exact List.length_pos_iff.mpr positive
  rw [first.fresh] at seen
  contradiction


end

end FormalProof4FHE.HasteBoots.NativeBabyBearScalarProbability
