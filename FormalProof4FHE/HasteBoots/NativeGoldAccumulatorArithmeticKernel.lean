module
public import FormalProof4FHE.HasteBoots.NativeGoldAccumulatorDuplicateMiss
@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeGoldAccumulatorArithmeticKernel
open MeasureTheory ProbabilityTheory
open OracleProgram (Program run runPrefix)
open InputIndexedOracle (World law)
open CompletedFirstReadKernel (completed)
open NativeGoldAccumulatorChallengeBinding (At)
open NativeGoldAccumulatorOwnerCut (readTables conditional_table_roots)

open NativeFields (Goldilocks)
open NativeRootMessage (Digest)
open ClassicalGoldRoleBundle (Bundle)
noncomputable section

def roundRate : ENNReal := ((7 : ENNReal) / Fintype.card Goldilocks)^4

/-- The two arithmetic equations and the two radix-copy equations use the same
19-round accumulator challenge. -/
def roundTest (duplicate : Bool) := if duplicate then NativeGoldAccumulatorDuplicateMiss.roundTest
  else NativeGoldAccumulatorArithmeticMiss.roundTest

/-- An arithmetic miss whose challenge stream is first read at this program position. -/
structure Witness (M : Type) {A : Type} (ambient : Program A) (bundle : Bundle) (dummy : Digest)
    (position : ℕ) (index : Fin 19) (duplicate which : Bool) (world : World) where
  round : At M index.val
  world_eq : round.world = world
  observed : (run (NativeGoldAccumulatorProgram.program round.ctx round.choose round.memory) round.world).run.2.Sublist
    (run ambient round.world).run.2
  first : ProgramFirstStreamRead.First ambient round.world round.entry.1.state.phase.pending.input
  position_eq : first.position = position
  safe : ¬ProgramReceiptCoverage.Bad ambient round.world
  collisionSafe : ¬ProgramReceiptCollision.Bad ambient round.world
  miss : let poly := round.difference (readTables bundle dummy (roundTest duplicate which index.val)) (run ambient world).run.2
         poly ≠ 0 ∧ poly.natDegree ≤ 7 ∧ ∀ lane : Fin 4,
           poly.eval (round.entry.1.state.values[lane.val]?.getD 0 : Goldilocks) = 0

theorem keyed (M : Type) {A : Type} (ambient : Program A) (bundle : Bundle) (dummy : Digest)
    (position : ℕ) (index : Fin 19) (duplicate which : Bool) (world : World) :
    (law[|{w | (completed ambient position w).run = (completed ambient position world).run}])
      {w | Nonempty (Witness M ambient bundle dummy position index duplicate which w)} ≤ roundRate := by
  have replay := ReceiptCandidateCompletion.replay (OracleProgram.prefix_replay position ambient)
  by_cases hit : ∃ base, (completed ambient position base).run = (completed ambient position world).run ∧
      Nonempty (Witness M ambient bundle dummy position index duplicate which base)
  · obtain ⟨base,fiber,⟨left⟩⟩ := hit
    rw [←fiber,←left.world_eq]
    have miss := left.miss
    have logEq := congrArg (fun w => (run ambient w).run.2) left.world_eq
    rw [←logEq] at miss
    have rate := conditional_table_roots (N := M) ambient left.round bundle dummy (roundTest duplicate which index.val)
      left.observed left.first left.safe left.collisionSafe miss.1 miss.2.1
    rw [left.position_eq] at rate
    apply le_trans _ rate
    apply FactorPosteriorMismatch.conditional_mono replay left.round.world
    rintro other inside ⟨right⟩
    have old := ReceiptCandidateCompletion.old_packet (fun w => runPrefix position ambient w) left.round.world other inside
    have l := left.first.selected
    have r := right.first.selected
    rw [left.position_eq] at l
    rw [right.position_eq,right.world_eq,old] at r
    exact ⟨right.round,right.world_eq,right.observed,Option.some.inj (l.symm.trans r),right.safe,
      right.first,right.position_eq,right.miss.2.2⟩
  · have empty := FactorPosteriorMismatch.conditional_mono replay world
      (fun other => Nonempty (Witness M ambient bundle dummy position index duplicate which other)) (fun _ => False) (by
        intro other inside occurs
        exact hit ⟨other,inside,occurs⟩)
    simp only [Set.ofPred_false,measure_empty] at empty
    exact empty.trans zero_le

/-- Either arithmetic equation can fail at any of the 19 compression rounds. -/
def Hazard (M : Type) {A : Type} (ambient : Program A) (bundle : Bundle) (dummy : Digest)
    (position : ℕ) (world : World) : Prop :=
  ∃ index duplicate which, Nonempty (Witness M ambient bundle dummy position index duplicate which world)

theorem position_bound (M : Type) {A : Type} (ambient : Program A) (bundle : Bundle) (dummy : Digest)
    (position : ℕ) (world : World) :
    (law[|{w | (completed ambient position w).run = (completed ambient position world).run}])
      {w | Hazard M ambient bundle dummy position w} ≤ 76*roundRate := by
  let μ := law[|{w | (completed ambient position w).run = (completed ambient position world).run}]
  have sides (i : Fin 19) (duplicate : Bool) : μ {w | ∃ side ∈ [false,true],
      Nonempty (Witness M ambient bundle dummy position i duplicate side w)} ≤ 2*roundRate := by
    apply (ConstructedGoldPbsHidingKernel.list_bound μ roundRate [false,true] _
      (fun side _ => keyed M ambient bundle dummy position i duplicate side world)).trans
    simp
  have equations (i : Fin 19) : μ {w | ∃ duplicate ∈ [false,true], ∃ side ∈ [false,true],
      Nonempty (Witness M ambient bundle dummy position i duplicate side w)} ≤ 2*(2*roundRate) := by
    apply (ConstructedGoldPbsHidingKernel.list_bound μ (2*roundRate) [false,true] _ (fun d _ => sides i d)).trans
    simp
  have allRounds := ConstructedGoldPbsHidingKernel.list_bound μ (2*(2*roundRate)) (List.finRange 19) _ (fun i _ => equations i)
  apply le_trans (measure_mono ?_) (allRounds.trans ?_)
  · rintro w ⟨i,d,side,occurs⟩
    exact ⟨i,by simp,d,by cases d <;> simp,side,by cases side <;> simp,occurs⟩
  · simp only [List.length_finRange,Nat.cast_ofNat,←mul_assoc]
    norm_num

/-- Charge each possible first read to the byte length of its selected input. -/
theorem conditional (M : Type) {A : Type} (ambient : Program A) (bundle : Bundle) (dummy : Digest)
    (position : ℕ) (world : World) :
    (law[|{w | (completed ambient position w).run = (completed ambient position world).run}])
      {w | Hazard M ambient bundle dummy position w} ≤
        CompletedFirstReadKernel.score (76*roundRate) (runPrefix position ambient world).run := by
  have replay := ReceiptCandidateCompletion.replay (OracleProgram.prefix_replay position ambient)
  unfold CompletedFirstReadKernel.score ScalarEquationWork.selectedBytes
  generalize selected : CausalStreamExposure.firstRead OracleProgramMachine.step (runPrefix position ambient world).run = input
  by_cases positive : 1 ≤ (input.getD []).length
  · apply (position_bound M ambient bundle dummy position world).trans
    cases input with
    | none => simp at positive
    | some key =>
      exact le_trans (le_of_eq (one_mul _).symm) (mul_le_mul' (by exact_mod_cast positive : (1 : ENNReal) ≤ key.length) le_rfl)
  · have empty := FactorPosteriorMismatch.conditional_mono replay world (Hazard M ambient bundle dummy position)
        (fun _ => False) (by
      rintro other inside ⟨i,d,side,⟨w⟩⟩
      have old := ReceiptCandidateCompletion.old_packet (fun v => runPrefix position ambient v) world other inside
      have sel := w.first.selected
      rw [w.position_eq,w.world_eq,old,selected] at sel
      rw [sel] at positive
      apply positive
      rw [Option.getD_some,w.round.layout.1]
      simp only [NativeGoldAccumulatorChallengeBinding.At.frames,TranscriptFrame.encodeMany,TranscriptFrame.encode,
        List.length_append,List.length_cons]
      omega)
    simp only [Set.ofPred_false,measure_empty] at empty
    exact empty.trans zero_le

/-- Sum the first-read charges over every position executed up to one instruction horizon. -/
theorem prefix_bound (M : Type) (bundle : Bundle) (dummy : Digest) (coins : Measure PrivateCoinReplay.Tape)
    (code : List PrivateCoinByteMachine.Instruction) (publicData : InputIndexedOracle.Input)
    (privateData : ClosedByteMachine.Tape → InputIndexedOracle.Input) (fuel : ℕ) :
    (coins.prod law) {execution : PrivateCoinReplay.Tape × World |
      ∃ position, Hazard M (InterpreterScalarLifetime.privateProgram code publicData execution.1 privateData fuel)
        bundle dummy position execution.2} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData*(76*roundRate) :=
  CompletedFirstReadKernel.prefix_bound (76*roundRate)
    (fun machine position world => Hazard M machine bundle dummy position world)
    (fun machine position world => conditional M machine bundle dummy position world)
    coins code publicData privateData fuel

open OracleProgram (bind)
open PrivateCoinByteMachine (State)
open InterpreterScalarLifetime (privateProgram)

/-- Keep a round witness when more instructions are executed. The input's first
read fixes the polynomial even when the continuation appends new source observations. -/
theorem continued {M A B : Type} {ambient : Program A} {bundle : Bundle} {dummy : Digest}
    {position : ℕ} {index : Fin 19} {duplicate which : Bool} {world : World}
    (w : Witness M ambient bundle dummy position index duplicate which world) (next : A → Program B)
    (safe : ¬ProgramReceiptCoverage.Bad (bind ambient next) world)
    (collision : ¬ProgramReceiptCollision.Bad (bind ambient next) world) :
    Nonempty (Witness M (bind ambient next) bundle dummy position index duplicate which world) := by
  obtain ⟨a,rfl,observed,first,pos,_,_,miss⟩ := w
  let later := ProgramContinuationPrefix.first first next
  have prefixEq := congrArg Prod.snd (ProgramContinuationPrefix.active_bind ambient next first.position a.world _ first.active)
  have included : (run ambient a.world).run.2.Sublist (run (bind ambient next) a.world).run.2 := by
    rw [OracleProgram.run_bind,ObservationReplay.run_bind]
    exact List.sublist_append_left _ _
  refine ⟨⟨a,rfl,observed.trans included,later,pos,safe,collision,?_⟩⟩
  have earlier := NativeGoldAccumulatorOwnerCut.difference_at_first a ambient first bundle dummy (roundTest duplicate which index.val)
  have extended := NativeGoldAccumulatorOwnerCut.difference_at_first a (bind ambient next) later bundle dummy (roundTest duplicate which index.val)
  change _ = a.difference _ (runPrefix first.position (bind ambient next) a.world).run.2 at extended
  rw [prefixEq,←earlier] at extended
  dsimp only at miss ⊢
  rw [extended]
  exact miss

def Charged {B : Type} (M : Type) (bundle : Bundle) (dummy : Digest) (machine : Program B) (world : World) : Prop :=
  (∃ position, Hazard M machine bundle dummy position world) ∨ GlobalReferenceBad.OtherBad machine world

theorem charged_continued (M : Type) (bundle : Bundle) (dummy : Digest) (machine : Program State) (next : State → Program State)
    (world : World) (occurred : Charged M bundle dummy machine world) : Charged M bundle dummy (bind machine next) world := by
  by_cases other : GlobalReferenceBad.OtherBad (bind machine next) world
  · exact Or.inr other
  rcases occurred with ⟨pos,i,d,side,⟨w⟩⟩ | bad
  · exact Or.inl ⟨pos,i,d,side,continued w next
      (fun coverage => other (Or.inr (Or.inr (Or.inl coverage))))
      (fun collision => other (Or.inr (Or.inr (Or.inr collision))))⟩
  · exact Or.inr (ReferenceContinuation.other machine next world bad)

/-- The arithmetic hazard or a non-root reference failure at any instruction horizon. -/
theorem lifetime_bound (M : Type) (bundle : Bundle) (dummy : Digest) (coins : Measure PrivateCoinReplay.Tape)
    (code : List PrivateCoinByteMachine.Instruction) (publicData : InputIndexedOracle.Input)
    (privateData : ClosedByteMachine.Tape → InputIndexedOracle.Input) :
    (coins.prod law) {execution : PrivateCoinReplay.Tape × World | ∃ fuel,
      Charged M bundle dummy (privateProgram code publicData execution.1 privateData fuel) execution.2} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData*(76*roundRate + 1/(2 : ENNReal)^159) := by
  apply CompletedFirstReadKernel.lifetime_bound _ (charged_continued M bundle dummy) coins code publicData privateData
  intro fuel
  rw [mul_add]
  exact (measure_union_le _ _).trans (add_le_add (prefix_bound M bundle dummy coins code publicData privateData fuel)
    ((PrivateCoinReferenceProbability.prefix_bound coins code publicData privateData fuel (2^160) (by positivity)).trans
      (mul_le_mul' le_rfl PrivateCoinReferenceProbability.rate_160)))

private theorem charge_round {M A B : Type} {bundle : Bundle} {dummy : Digest} {machine : Program B}
    {subprogram : Program A} {duplicate side : Bool} {i : Fin 19} (a : At M i.val)
    (history : (run (NativeGoldAccumulatorProgram.program a.ctx a.choose a.memory) a.world).run.2.Sublist (run machine a.world).run.2)
    (sub : (run subprogram a.world).run.2.Sublist (run machine a.world).run.2)
    (drawn : NativeGoldNttCompressionLayout.Drawn a.world a.entry.1 (run subprogram a.world).run.2)
    (bad : ¬GlobalReferenceBad.OtherBad machine a.world)
    (miss : let poly := a.difference (readTables bundle dummy (roundTest duplicate side i.val)) (run machine a.world).run.2
            poly ≠ 0 ∧ poly.natDegree ≤ 7 ∧ ∀ lane : Fin 4,
              poly.eval (a.entry.1.state.values[lane.val]?.getD 0 : Goldilocks) = 0) :
    Charged M bundle dummy machine a.world := by
  have origin := NativeGoldAccumulatorProgram.program_origin a.ctx a.choose a.memory a.world a.work a.result a.verified
  have trace := NativeGoldAccumulatorSampling.compress_trace a.work.queries.bound.first.parameters.width a.ctx.fieldFuel
    a.work.queries.bound.first.parameters.numVariables.val ⟨a.work.queries.bound.parent,[]⟩ a.world
  have info := trace.requests a.work.queries.compression origin.sampled a.entry (List.mem_of_getElem? a.found)
  have count := (congrArg Fin.val (info.resolve_left (by simp)).2).trans a.width
  obtain ⟨first⟩ := NativeFieldCollectorLogs.first machine (NativeFieldCollectorLogs.mono drawn.source sub)
    drawn.complete (by rw [count]; decide) (by decide +kernel)
  have access : ProgramFirstStreamRead.First machine a.world a.entry.1.state.phase.pending.input := by
    rw [drawn.pending]
    exact first
  exact Or.inl ⟨access.position,i,duplicate,side,⟨a,rfl,history,access,rfl,
    fun coverage => bad (Or.inr (Or.inr (Or.inl coverage))),
    fun collision => bad (Or.inr (Or.inr (Or.inr collision))),miss⟩⟩

/-- In the ambient machine history, false accepted arithmetic is either an incorrect
source opening or a lifetime-chargeable accumulator or reference event. -/
theorem standard_event {M B : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context M)
    (memory : M) (world : World) (machine : Program B)
    (observed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.2.Sublist
      (run machine world).run.2)
    (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix M) (reached : NativeGoldKeySwitchProgram.Reached M)
    (work : NativeGoldKeySwitchExtraction.Work) (progress : NativeGoldRelationOpenings.Progress M)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 =
      .verification prior (.verification reached (.verification work (.done progress))))
    (dummy : Digest) (wrong : ConstructedGoldPbsBlindSplit.WrongArithmetic
      (ConstructedGoldPbsBlindSplit.tables dummy world (run machine world).run.2 ctx)) :
    let native := ConstructedGoldClassicalAccumulatorEntry.nativeContext
      (ConstructedGoldClassicalStandardEntry.original ctx).monomial.accumulator prior.prior.built prior.prior.radix
    (∃ r ∈ prior.prior.progress.receipts, r.call.index < 5 ∧
      let runtime := r.call.context native.tables native.fieldFuel r.before
      ∃ prepared, ConstructedGoldNativeOpening.PublicWrong ctx.bundle .coefficients runtime dummy world r.work prepared
        (run machine world).run.2) ∨ Charged M ctx.bundle dummy machine world := by
  by_cases bad : GlobalReferenceBad.OtherBad machine world
  · exact Or.inr (Or.inr bad)
  obtain opening | ⟨side,i,a,rfl,_,sub,drawn,miss⟩ :=
    NativeGoldAccumulatorArithmeticMiss.standard_cases ctx memory world prior reached work progress computed dummy _ wrong
  · exact Or.inl opening
  · exact Or.inr (charge_round (duplicate := false) (side := side) (i := i) a (sub.trans observed) observed drawn bad miss)

/-- Lifetime event for false duplicate rows or an incorrect accumulator opening. -/
theorem duplicate_event {M B : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context M)
    (memory : M) (world : World) (machine : Program B)
    (observed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.2.Sublist
      (run machine world).run.2)
    (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix M) (reached : NativeGoldKeySwitchProgram.Reached M)
    (work : NativeGoldKeySwitchExtraction.Work) (progress : NativeGoldRelationOpenings.Progress M)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 =
      .verification prior (.verification reached (.verification work (.done progress))))
    (dummy : Digest) (wrong : ConstructedGoldPbsBlindSplit.WrongDuplicate
      (ConstructedGoldPbsBlindSplit.tables dummy world (run machine world).run.2 ctx)) :
    let native := ConstructedGoldClassicalAccumulatorEntry.nativeContext
      (ConstructedGoldClassicalStandardEntry.original ctx).monomial.accumulator prior.prior.built prior.prior.radix
    (∃ r ∈ prior.prior.progress.receipts, let runtime := r.call.context native.tables native.fieldFuel r.before
      ∃ prepared, ConstructedGoldNativeOpening.PublicWrong ctx.bundle .coefficients runtime dummy world r.work prepared
        (run machine world).run.2) ∨ Charged M ctx.bundle dummy machine world := by
  by_cases bad : GlobalReferenceBad.OtherBad machine world
  · exact Or.inr (Or.inr bad)
  obtain opening | ⟨side,i,a,rfl,_,sub,drawn,miss⟩ :=
    NativeGoldAccumulatorDuplicateMiss.standard_cases ctx memory world prior reached work progress computed dummy _ wrong
  · exact Or.inl opening
  · exact Or.inr (charge_round (duplicate := true) (side := side) (i := i) a (sub.trans observed) observed drawn bad miss)

end
end FormalProof4FHE.HasteBoots.NativeGoldAccumulatorArithmeticKernel
