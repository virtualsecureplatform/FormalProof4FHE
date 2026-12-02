module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsProductCandidates
public import FormalProof4FHE.HasteBoots.NativeGoldRelationTailKernel
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsTailWork
@[expose] public section

/-! Deterministic preparation for charging the first-reduction hiding event
and the tail-round root event of the key-product ZeroCheck of the final key
switch to the relation kernels `NativeGoldRelationHidingKernel` and
`NativeGoldRelationTailKernel`, for the relation instance
`ConstructedGoldPbsProductCandidates.candidates`.

Claimed: the compiled product shape has maximal term arity exactly two when
there is at least one digit (`arity`), so its first-round degree is
`(2*4-1)*2 = 14` and its tail messages have at most `22` words; the facts of
the accepted product ZeroCheck used by the kernels (`zero`); the relation
decoder returns the bound frame on the first-reduction stream input and on
every tail-round stream input (`first_decoded`, `round_decoded`); for factor
views in an ambient history, the hiding event and the tail-round root event
of `ConstructedGoldPbsProductExposure.source factors` yield kernel hazards of
the ambient program, at rates `(15/q)^4` and `(21/q)^4` per round with eight
rounds, unless the ambient program has a non-root reference event
(`hiding_event`, `tail_event`). Not claimed: any probability bound. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsProductZeroExposure
open ConstructedGoldPbsIncrementSplit (Factors)
open ConstructedGoldPbsProductExposure (source)
open ConstructedGoldPbsProductCandidates (candidates)
open ConstructedGoldClassicalKeySwitchEntry (Context Prefix program nativeContext)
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

private theorem term_arities {indices : List ℕ} {terms : List NativeGoldPackedShape.Term}
    (related : List.Forall₂ (fun index term =>
      ((NativeGoldPbsValidation.checked (2*index)).bind (fun first =>
        (NativeGoldPbsValidation.checked (2*index+1)).map (fun last =>
          ((1,⟨[first,last],by change 2 < 2^64; decide⟩) : NativeGoldPackedShape.Term)))) = some term) indices terms) :
    ∀ term ∈ terms, term.2.val.length = 2 := by
  induction related with
  | nil => simp
  | @cons index term indices terms computed tail ih =>
      intro value member
      rcases List.mem_cons.mp member with same | later
      · subst value
        obtain ⟨first,_,rest⟩ := Option.bind_eq_some_iff.mp computed
        obtain ⟨last,_,same⟩ := Option.map_eq_some_iff.mp rest
        cases same
        rfl
      · exact ih value later

private theorem fold_bound (terms : List NativeGoldPackedShape.Term) (budget : ℕ)
    (bounds : ∀ term ∈ terms, term.2.val.length ≤ budget) :
    terms.foldr (fun term rest => max term.2.val.length rest) 0 ≤ budget := by
  induction terms with
  | nil => exact Nat.zero_le _
  | cons head tail ih =>
    exact max_le (bounds head List.mem_cons_self) (ih (fun term member => bounds term (List.mem_cons_of_mem head member)))

/-- The compiled key-product shape with at least one digit has maximal term
arity exactly two. -/
theorem arity (input : NativeGoldKeySwitchWire.Input) (count : NativeUsizeMessage.Usize) (shape : NativeGoldPackedShape.Shape)
    (computed : NativeGoldKeySwitchWire.productShape input count = some shape) (positive : 0 < count.val) :
    maxArity shape = 2 := by
  obtain ⟨factorWord,_,rest⟩ := Option.bind_eq_some_iff.mp computed
  obtain ⟨terms,termsAt,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨last,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  have related := NativeGoldNttRelationData.mapM_related _ _ _ termsAt
  have length : terms.length = count.val := by simpa only [List.length_range] using related.length_eq.symm
  have arities := term_arities related
  dsimp only at rest
  split at rest
  · cases Option.some.inj rest
    apply le_antisymm
    · apply fold_bound
      intro term member
      rcases List.mem_append.mp member with original | endpoint
      · exact (arities term original).le
      · cases List.mem_singleton.mp endpoint
        change 1 ≤ 2
        decide
    · obtain ⟨term,member⟩ := List.exists_mem_of_length_pos (l := terms) (by omega)
      have inside := NativeGoldPackedShape.arity_le ⟨(input.parameters 1).numVariables,(input.parameters 1).width,factorWord,
        ⟨terms++[_],by assumption⟩⟩ term (List.mem_append_left _ member)
      rw [arities term member] at inside
      exact inside
  · cases rest

variable {Memory : Type} {dummy : Digest} {ctx : Context Memory} {world : World} {prior : Prefix Memory}
  {reached : Reached Memory}

/-- Facts of the accepted product ZeroCheck used by the relation kernels. -/
theorem zero {A : Type} (memory : Memory) (outer : Program A)
    (observed : (run (program ctx memory) world).run.2.Sublist (run outer world).run.2)
    (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    (digits : reached.product.front.bound.digits.val = 13) :
    reached.product.machine = (execute reached.product.context.shape reached.product.context.proof.zero
        reached.product.context.zeroFuel (initial reached.product.prepared.parent reached.product.context.shape
          reached.product.context.proof.zero) world).1 ∧
      reached.product.machine.inner.control = .finished [reached.product.claim] ∧
      Framed reached.product.prepared.parent ∧
      (execute reached.product.context.shape reached.product.context.proof.zero reached.product.context.zeroFuel
        (initial reached.product.prepared.parent reached.product.context.shape reached.product.context.proof.zero) world).2.Sublist
          (run outer world).run.2 ∧
      Small reached.product.context.shape ∧ reached.product.context.shape.width.val = 4 ∧
      reached.product.context.shape.numVariables.val = 9 ∧ maxArity reached.product.context.shape = 2 := by
  let original := ctx.monomial.accumulator.radix.ntt
  have shaped := ConstructedGoldPbsProductEqualityExposure.geometry ctx memory world prior reached work progress computed
  obtain ⟨framed,bindingAt,small,valid⟩ := ConstructedGoldPbsProductCandidates.bound memory work progress computed
  have actual := ConstructedGoldClassicalKeySwitchEntry.program_origin ctx memory world prior _ computed
  have native := NativeGoldKeySwitchProgram.program_origin (nativeContext ctx prior) original.single original.batch prior.progress.memory world reached _ actual.2
  have front := NativeGoldKeySwitchPrefix.program_origin (nativeContext ctx prior).front original.single original.batch prior.progress.memory world
    reached.product.front reached.product.ntt reached.product.context _ native.front
  have assembled := NativeGoldKeySwitchPrefix.productContext_spec _ _ _ _ front.assembled
  obtain ⟨before,preparedAt,machineAt,finished,_,_,_⟩ := NativeGoldRelationVerification.program_origin reached.product.context
    original.single reached.product.ntt.memory world reached.product.prepared reached.product.machine reached.product.claim
    reached.product.query reached.product.parent _ front.verified
  have bound : Framed reached.product.prepared.parent := by
    rw [bindingAt]
    exact NativeTranscriptFraming.absorb _ framed 1 _ _ valid
  have inRelation : (execute reached.product.context.shape reached.product.context.proof.zero reached.product.context.zeroFuel
      (initial reached.product.prepared.parent reached.product.context.shape reached.product.context.proof.zero) world).2.Sublist
      (run (NativeGoldRelationVerification.program reached.product.context original.single reached.product.ntt.memory) world).run.2 := by
    rw [NativeGoldRelationVerification.program_observations reached.product.context original.single reached.product.ntt.memory world
      reached.product.prepared reached.product.machine reached.product.claim reached.product.query reached.product.parent _ front.verified]
    exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
  have inPrefix : (run (NativeGoldRelationVerification.program reached.product.context original.single reached.product.ntt.memory) world).run.2.Sublist
      (run (NativeGoldKeySwitchPrefix.program (nativeContext ctx prior).front original.single original.batch prior.progress.memory) world).run.2 := by
    rw [NativeGoldKeySwitchNttHistory.observations (nativeContext ctx prior).front original.single original.batch prior.progress.memory world
      reached.product.front reached.product.ntt reached.product.context _ native.front]
    exact (((List.sublist_append_right _ _).trans (List.sublist_append_right _ _)).trans
      (List.sublist_append_right _ _)).trans (List.sublist_append_right _ _)
  have inSwitch : (run (NativeGoldKeySwitchPrefix.program (nativeContext ctx prior).front original.single original.batch prior.progress.memory) world).run.2.Sublist
      (run (NativeGoldKeySwitchProgram.program (nativeContext ctx prior) original.single original.batch prior.progress.memory) world).run.2 := by
    rw [NativeGoldKeySwitchProgram.program_observations (nativeContext ctx prior) original.single original.batch prior.progress.memory world reached _ actual.2]
    exact List.sublist_append_left _ _
  exact ⟨machineAt,finished,bound,((inRelation.trans inPrefix).trans inSwitch).trans
    ((ConstructedGoldClassicalExtractionHistory.keySwitch_observed ctx memory world prior reached work progress computed).trans observed),
    small,shaped.1,shaped.2,arity _ _ _ assembled.1 (by rw [digits]; decide)⟩

/-- The decoder returns the bound relation frame on the first-reduction stream input. -/
theorem first_decoded (memory : Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    (draw : Draw)
    (member : draw ∈ (execute reached.product.context.shape reached.product.context.proof.zero reached.product.context.zeroFuel
      (initial reached.product.prepared.parent reached.product.context.shape reached.product.context.proof.zero) world).1.inner.draws)
    (width : ℕ) (purpose : draw.request.purpose = .first width)
    (checked : NativeGoldPackedChecks.checkFirst reached.product.context.shape reached.product.context.proof.zero.first = true) :
    NativeGoldRelationKeyDecoder.decode (fieldPhase draw.request).pending.input =
      some (reached.product.context.shape,contexts reached.product.prepared.keys,roots reached.product.prepared.keys) := by
  obtain ⟨framed,bindingAt,small,valid⟩ := ConstructedGoldPbsProductCandidates.bound memory work progress computed
  refine NativeGoldRelationKeyDecoder.decode_complete reached.product.context.parent (fieldPhase draw.request).pending framed _ _ valid ?_
  intro marker named
  rw [← bindingAt]
  exact NativeGoldSingleZeroFirstFixation.first_draw_avoiding reached.product.prepared.parent reached.product.context.shape _
    reached.product.context.zeroFuel world small checked draw member width purpose marker
    (NativeGoldRelationKeyDecoder.named_zero named)

/-- The decoder returns the bound relation frame on a tail-round stream input. -/
theorem round_decoded (memory : Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    (draw : Draw)
    (member : draw ∈ (execute reached.product.context.shape reached.product.context.proof.zero reached.product.context.zeroFuel
      (initial reached.product.prepared.parent reached.product.context.shape reached.product.context.proof.zero) world).1.inner.draws)
    (width : ℕ) (packet : NativeGoldPackedZeroWire.RoundPacket) (purpose : draw.request.purpose = .round width packet)
    (message : Row) (head : packet.messages.val.head? = some message) (sized : message.val.length ≤ 7176) :
    NativeGoldRelationKeyDecoder.decode (fieldPhase draw.request).pending.input =
      some (reached.product.context.shape,contexts reached.product.prepared.keys,roots reached.product.prepared.keys) := by
  obtain ⟨framed,bindingAt,small,valid⟩ := ConstructedGoldPbsProductCandidates.bound memory work progress computed
  refine NativeGoldRelationKeyDecoder.decode_complete reached.product.context.parent (fieldPhase draw.request).pending framed _ _ valid ?_
  intro marker named
  rw [← bindingAt]
  exact NativeGoldSingleZeroRoundFixation.round_draw_avoiding reached.product.prepared.parent reached.product.context.shape _
    reached.product.context.zeroFuel world small draw member width packet purpose message head sized marker
    (NativeGoldRelationKeyDecoder.named_zero named)

/-- The hiding event of the product ZeroCheck for factor views in an ambient
history is a relation-kernel hazard of the ambient program or one of its
non-root reference events. -/
theorem hiding_event {A : Type} (memory : Memory) (outer : Program A)
    (observed : (run (program ctx memory) world).run.2.Sublist (run outer world).run.2)
    (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    (digits : reached.product.front.bound.digits.val = 13)
    (factors : Factors dummy ctx world prior reached (run outer world).run.2)
    (info : NativeGoldPackedZeroPreflight.Info) (admitted : Admitted reached.product.context.shape)
    (draw : Draw) (first : Pair) (claim : List GoldWord) (points : List (List GoldWord))
    (facts : NativeGoldSingleFirstData.Facts world reached.product.context.shape reached.product.context.proof.zero
      reached.product.machine.inner draw first claim points)
    (count : reached.product.context.proof.zero.first.val.length = reached.product.context.shape.width.val)
    (widths : ∀ message ∈ reached.product.context.proof.zero.first.val, message.val.length = info.degree+1)
    (hidden : NativeGoldSingleZeroRecovery.FirstHiding world reached.product.context.shape reached.product.context.proof.zero
      reached.product.machine.inner info admitted draw first claim points facts count widths (source factors)) :
    (∃ position, NativeGoldRelationHidingKernel.Hazard outer (candidates ctx.monomial.accumulator.radix.ntt.bundle dummy)
        ConstructedGoldPbsHidingKernel.rate position world) ∨ GlobalReferenceBad.OtherBad outer world := by
  by_cases coverage : ProgramReceiptCoverage.Bad outer world
  · exact Or.inr (Or.inr (Or.inr (Or.inl coverage)))
  by_cases collision : ProgramReceiptCollision.Bad outer world
  · exact Or.inr (Or.inr (Or.inr (Or.inr collision)))
  left
  obtain ⟨machineAt,finished,framed,history,small,width,vars,arityAt⟩ := zero memory outer observed work progress computed digits
  generalize reached.product.machine = machine at machineAt finished facts hidden
  subst machineAt
  have requested : draw.request.count.val = 20 := by rw [facts.requested,width]
  have logged := (NativeGoldSingleZeroFieldInvariant.initialized_history world reached.product.prepared.parent
    reached.product.context.shape reached.product.context.proof.zero reached.product.context.zeroFuel).1 draw facts.member
  obtain ⟨read⟩ := NativeFieldCollectorLogs.first outer (NativeFieldCollectorLogs.mono logged.1 history) facts.completed.2.1
    (by omega) (by decide +kernel)
  obtain ⟨_,_,begun,_⟩ := NativeGoldSingleZeroReturned.returned reached.product.prepared.parent reached.product.context.shape
    reached.product.context.proof.zero reached.product.context.zeroFuel world [reached.product.claim] finished
  have checked := (NativeGoldSingleZeroWire.begin_spec _ _ _ _ _ begun).2.1
  obtain ⟨degree,validated,_,rowsAt⟩ := NativeGoldPackedChecks.first_checked reached.product.context.shape
    reached.product.context.proof.zero.first checked
  have degreeAt : degree = 14 := by
    have formula := ((NativeGoldPackedShape.validate_iff reached.product.context.shape degree).mp validated).2
    rw [formula]
    unfold NativeGoldPackedShape.roundDegree
    rw [width,arityAt]
  obtain ⟨message,inside⟩ := List.exists_mem_of_length_pos (l := reached.product.context.proof.zero.first.val) (by
    rw [count,width]
    decide)
  have exact : info.degree = 14 := by
    have sent := widths message inside
    have native := (rowsAt message inside).1
    omega
  have decoded := first_decoded memory work progress computed draw facts.member _ facts.purpose checked
  have listed := ConstructedGoldPbsProductCandidates.member memory outer work progress computed digits factors read decoded
  obtain ⟨component,nonzero,_,degrees,hides⟩ := hidden
  exact ⟨read.position,⟨reached.product.context.shape,source factors⟩,⟨{
    parent := reached.product.prepared.parent
    proof := reached.product.context.proof.zero
    fuel := reached.product.context.zeroFuel
    output := [reached.product.claim]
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

/-- The tail-round root event of the product ZeroCheck for factor views in an
ambient history is a relation-kernel hazard of the ambient program or one of
its non-root reference events. -/
theorem tail_event {A : Type} (memory : Memory) (outer : Program A)
    (observed : (run (program ctx memory) world).run.2.Sublist (run outer world).run.2)
    (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    (digits : reached.product.front.bound.digits.val = 13)
    (factors : Factors dummy ctx world prior reached (run outer world).run.2)
    (info : NativeGoldPackedZeroPreflight.Info) (admitted : Admitted reached.product.context.shape)
    (draw : Draw) (first : Pair) (claim : List GoldWord) (points : List (List GoldWord))
    (facts : NativeGoldSingleFirstData.Facts world reached.product.context.shape reached.product.context.proof.zero
      reached.product.machine.inner draw first claim points)
    (failed : NativeGoldSingleTailRecovery.RootEvent world reached.product.context.shape reached.product.context.proof.zero
      reached.product.machine.inner info admitted
      (NativeGoldSingleFirstTailSource.reduced world reached.product.context.shape reached.product.context.proof.zero
        reached.product.machine.inner draw first claim points facts (source factors))) :
    (∃ position, NativeGoldRelationTailKernel.Hazard outer (candidates ctx.monomial.accumulator.radix.ntt.bundle dummy) 8
        ConstructedGoldPbsTailKernel.roundRate position world) ∨ GlobalReferenceBad.OtherBad outer world := by
  by_cases coverage : ProgramReceiptCoverage.Bad outer world
  · exact Or.inr (Or.inr (Or.inr (Or.inl coverage)))
  by_cases collision : ProgramReceiptCollision.Bad outer world
  · exact Or.inr (Or.inr (Or.inr (Or.inr collision)))
  left
  obtain ⟨machineAt,finished,framed,history,small,width,vars,arityAt⟩ := zero memory outer observed work progress computed digits
  generalize reached.product.machine = machine at machineAt finished facts failed
  subst machineAt
  obtain ⟨front,entry,later,ordered,_,message,previous,next,roundFacts,messageSize,_,nonzero,bounded,_,roots⟩ := failed
  have found : (execute reached.product.context.shape reached.product.context.proof.zero reached.product.context.zeroFuel
      (initial reached.product.prepared.parent reached.product.context.shape reached.product.context.proof.zero) world).1.inner.rounds[front.length]? =
      some entry := by
    rw [ordered]
    simp
  obtain ⟨read⟩ := NativeGoldSingleZeroReturned.completed_round_first_read outer reached.product.prepared.parent
    reached.product.context.shape reached.product.context.proof.zero reached.product.context.zeroFuel world [reached.product.claim]
    finished front.length entry found (by rw [width]; decide) history
  obtain ⟨round,_,_⟩ := NativeGoldSingleZeroReturned.completed_round _ _ _ _ world [reached.product.claim] finished front.length
    entry found
  have member := List.mem_of_getElem? (NativeGoldSingleZeroRoundFixation.round_at _ _ _ _ world [reached.product.claim] finished
    front.length entry found)
  have sized : message.val.length ≤ 22 := by
    have bound := NativeGoldSingleZeroRoundFixation.message_length_le _ _ _ _ world [reached.product.claim] finished front.length
      entry message previous next roundFacts 2 arityAt.le
    rw [width] at bound
    exact bound
  have head : entry.packet.messages.val.head? = some message := by
    rw [roundFacts.packet]
    rfl
  have decoded := round_decoded memory work progress computed entry.draw member _ _ round.purpose message head
    (sized.trans (by decide))
  have listed := ConstructedGoldPbsProductCandidates.member memory outer work progress computed digits factors read decoded
  exact ⟨read.position,⟨reached.product.context.shape,source factors⟩,front.length,⟨{
    parent := reached.product.prepared.parent
    proof := reached.product.context.proof.zero
    fuel := reached.product.context.zeroFuel
    output := [reached.product.claim]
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
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsProductZeroExposure
