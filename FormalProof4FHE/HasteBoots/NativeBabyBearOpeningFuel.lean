module

public import FormalProof4FHE.HasteBoots.NativeBabyBearPbsExecution

@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeBabyBearOpeningFuel

open NativeBabyBearPbsExecution (ObservedFieldSuspension)
open NativeFields (BabyBear babyBearModulus)
open NativeTranscript (Transcript)
open NativeRootMessage (Digest)
open NativeUsizeMessage (Usize)
open InputIndexedOracle (Input World)
open OracleProgram (Program run bind)
open NativeBabyBearColumnChecks (BatchParameters RawQuery BatchQueries BatchClaims RawBatchResponses)
open NativeBabyBearColumnAuthentication (Row Column)

private def Simulates (world : World) (capped larger : Program (Option Transcript)) : Prop :=
  ∀ returned, (run larger world).run.1 = some returned →
    (run capped world).run.1 = some returned ∨ world ∈ ObservedFieldSuspension capped babyBearModulus

private theorem Simulates.same (world : World) (program : Program (Option Transcript)) :
    Simulates world program program := fun _ accepted => Or.inl accepted

private theorem Simulates.hash (world : World) (input : Input) (capped larger : Digest → Program (Option Transcript))
    (simulation : Simulates world (capped (InputIndexedOracle.sha512 world input))
      (larger (InputIndexedOracle.sha512 world input))) :
    Simulates world (.hash input capped) (.hash input larger) := by
  intro returned accepted
  let context := InputIndexedOracle.sha512 world input
  have reached : (run (larger context) world).run.1 = some returned := accepted
  rcases simulation returned reached with reproduced | suspended
  · exact Or.inl reproduced
  · exact Or.inr (ObservedFieldSuspension.of_sublist suspended (List.sublist_cons_self _ _))

private theorem Simulates.after (world : World) (capped larger : Program (Option Transcript))
    (next : Option Transcript → Program (Option Transcript)) (reject : next none = .pure none)
    (simulation : Simulates world capped larger) :
    Simulates world (bind capped next) (bind larger next) := by
  intro returned accepted
  rw [OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
  cases reached : (run larger world).run.1 with
  | none =>
    rw [reached, reject] at accepted
    contradiction
  | some middle =>
    rw [reached] at accepted
    rcases simulation middle reached with reproduced | suspended
    · left
      rw [OracleProgram.run_bind, ObservationReplay.run_bind, reproduced]
      exact accepted
    · exact Or.inr (ObservedFieldSuspension.of_sublist suspended (by
        rw [OracleProgram.run_bind, ObservationReplay.run_bind]
        exact List.sublist_append_left _ _))

private theorem Simulates.before {A : Type} (world : World) (preceding : Program A)
    (capped larger : A → Program (Option Transcript))
    (simulation : Simulates world (capped (run preceding world).run.1) (larger (run preceding world).run.1)) :
    Simulates world (bind preceding capped) (bind preceding larger) := by
  intro returned accepted
  rw [OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
  rcases simulation returned accepted with reproduced | suspended
  · left
    rw [OracleProgram.run_bind, ObservationReplay.run_bind]
    exact reproduced
  · exact Or.inr (ObservedFieldSuspension.of_sublist suspended (by
      rw [OracleProgram.run_bind, ObservationReplay.run_bind]
      exact List.sublist_append_right _ _))

private theorem Simulates.chain (world : World) (capped larger : Program (Option Transcript))
    (smallNext bigNext : Transcript → Program (Option Transcript))
    (head : Simulates world capped larger) (tail : ∀ parent, Simulates world (smallNext parent) (bigNext parent)) :
    Simulates world (bind capped (fun result => result.elim (.pure none) smallNext))
      (bind larger (fun result => result.elim (.pure none) bigNext)) := by
  intro returned accepted
  rw [OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
  cases reached : (run larger world).run.1 with
  | none =>
    rw [reached] at accepted
    contradiction
  | some middle =>
    rw [reached] at accepted
    rcases head middle reached with reproduced | stopped
    · rcases tail middle returned accepted with finished | stopped
      · left
        rw [OracleProgram.run_bind, ObservationReplay.run_bind, reproduced]
        exact finished
      · exact Or.inr (ObservedFieldSuspension.of_sublist stopped (by
          rw [OracleProgram.run_bind, ObservationReplay.run_bind, reproduced]
          exact List.sublist_append_right _ _))
    · exact Or.inr (ObservedFieldSuspension.of_sublist stopped (by
        rw [OracleProgram.run_bind, ObservationReplay.run_bind]
        exact List.sublist_append_left _ _))

private theorem prime_simulates (world : World) (fuel : ℕ) (enough : 2 ^ 16 ≤ fuel)
    (parent : Transcript) (label : Input) (count : Usize) (countBound : count.val ≤ 36864)
    (next : NativeFieldVector.State → Transcript → Program (Option Transcript)) :
    let verify := fun budget => bind (NativePrimeRequest.request babyBearModulus budget parent .vector label count)
      (fun status => match status with
        | .suspended _ => .pure none
        | .finished state reached => next state reached)
    Simulates world (verify (2 ^ 16)) (verify fuel) := by
  intro verify returned accepted
  let sampler := fun budget => NativePrimeRequest.request babyBearModulus budget parent .vector label count
  have ran : ∀ budget, (run (verify budget) world).run.1 =
      (run (match (run (sampler budget) world).run.1 with
        | .suspended _ => .pure none
        | .finished state reached => next state reached) world).run.1 := by
    intro budget
    rw [OracleProgram.run_bind, ObservationReplay.run_bind]
  cases capped : (run (sampler (2 ^ 16)) world).run.1 with
  | suspended pending =>
    apply Or.inr
    refine ⟨count.val, countBound, NativePrimeRequest.prepare parent .vector, label, pending, ?_, ?_⟩
    · simpa only [sampler, NativePrimeRequest.request_eq_collector] using capped
    · rw [show NativeFieldVector.request babyBearModulus (2 ^ 16) (NativePrimeRequest.prepare parent .vector)
        label count.val = sampler (2 ^ 16) from (NativePrimeRequest.request_eq_collector _ _ _ _ _ _).symm]
      unfold verify
      rw [OracleProgram.run_bind, ObservationReplay.run_bind]
      exact List.sublist_append_left _ _
  | finished state reached =>
    have stable := NativeFieldFuelLimit.typedPrime_stable babyBearModulus parent .vector label count
    have original : (run (sampler (2 ^ 16)) world).run =
        (.finished state reached, (run (sampler (2 ^ 16)) world).run.2) := Prod.ext capped rfl
    have later := congrArg Prod.fst
      (stable (2 ^ 16) fuel world state reached _ enough original)
    rw [ran, later] at accepted
    left
    rw [ran, capped]
    exact accepted

open NativeBabyBearSingleOpening (verifyFromParametersTranscript) in
/-- The single-opening verifier differs across analysis budgets only when its
prime-field sampler suspends. The response and column checks then use the
same challenges and transcript whenever the capped sampler finishes. -/
theorem single (world : World) (parameters : BatchParameters) (fuel : ℕ) (enough : 2 ^ 16 ≤ fuel)
    (query : RawQuery) (claim : Row) (responses : NativeBabyBearSingleOpening.Responses)
    (parent : Transcript) (root : Digest) (columns : List Column)
    (bounded : ∀ g, NativeBrakedownParameters.build NativeGoldBlockCode.description parameters = some g →
      g.randomCount.val ≤ 36864)
    (returned : Transcript)
    (accepted : (run (verifyFromParametersTranscript parameters fuel query claim responses parent root columns)
      world).run.1 = some returned) :
    (run (verifyFromParametersTranscript parameters (2 ^ 16) query claim responses parent root columns)
      world).run.1 = some returned ∨ world ∈ ObservedFieldSuspension
      (verifyFromParametersTranscript parameters (2 ^ 16) query claim responses parent root columns) babyBearModulus := by
  revert returned
  change Simulates world _ _
  unfold verifyFromParametersTranscript
  split
  · split
    · exact Simulates.same _ _
    next g built =>
      split
      · split
        · exact Simulates.same _ _
        · apply Simulates.hash
          unfold NativeBabyBearSingleOpening.random
          apply prime_simulates world fuel enough
          exact bounded g built
      · exact Simulates.same _ _
  · exact Simulates.same _ _

open NativeBabyBearBatchTranscript (verifyBoundBatchTranscript verifyBatchClaimsTranscript
  verifyFromParametersTranscript) in
/-- The batch opening preserves the returned transcript across budgets or
exposes the capped random linear test as a suspended request. -/
theorem batch (world : World) (parameters : BatchParameters) (fuel : ℕ) (enough : 2 ^ 16 ≤ fuel)
    (queries : BatchQueries) (claims : BatchClaims) (responses : RawBatchResponses)
    (parent : Transcript) (root : Digest) (columns : List Column)
    (bounded : ∀ g, NativeBrakedownParameters.build NativeGoldBlockCode.description parameters = some g →
      g.randomCount.val ≤ 36864)
    (returned : Transcript)
    (accepted : (run (verifyFromParametersTranscript parameters fuel queries claims responses parent root columns)
      world).run.1 = some returned) :
    (run (verifyFromParametersTranscript parameters (2 ^ 16) queries claims responses parent root columns)
      world).run.1 = some returned ∨ world ∈ ObservedFieldSuspension
      (verifyFromParametersTranscript parameters (2 ^ 16) queries claims responses parent root columns) babyBearModulus := by
  revert returned
  change Simulates world _ _
  unfold verifyFromParametersTranscript
  split
  · split
    · exact Simulates.same _ _
    next g built =>
      apply Simulates.hash
      unfold verifyBatchClaimsTranscript
      split
      · exact Simulates.same _ _
      · apply Simulates.after
        · split <;> rfl
        unfold verifyBoundBatchTranscript
        split
        · exact Simulates.same _ _
        · split
          · exact Simulates.same _ _
          · unfold NativeBabyBearColumnChecks.batchRandom
            apply prime_simulates world fuel enough
            exact bounded g built
  · exact Simulates.same _ _

open NativeBabyBearLookupRegistry (VerifierStage) in
/-- Wrap a single opening in its verifier stage interface, preserving the
stage's observation budgets and changing only the sampler allowance. -/
theorem single_stage (world : World) (parameters : BatchParameters) (fuel : ℕ) (enough : 2 ^ 16 ≤ fuel)
    (query : RawQuery) (claim : Row) (responses : NativeBabyBearSingleOpening.Responses)
    (root : Digest) (columns : List Column) (stage : VerifierStage)
    (bounded : ∀ g, NativeBrakedownParameters.build NativeGoldBlockCode.description parameters = some g →
      g.randomCount.val ≤ 36864) :
    let opening := fun budget parent =>
      NativeBabyBearSingleOpening.verifyFromParametersTranscript parameters budget query claim responses parent root columns
    NativeBabyBearPbsExecution.StageFuelSimulation babyBearModulus world
      {stage with runFrom := opening (2 ^ 16)} {stage with runFrom := opening fuel} := by
  intro opening parent returned accepted
  exact single world parameters fuel enough query claim responses parent root columns bounded returned accepted

open NativeBabyBearRadixProgram (babyBearKeySwitchKnownInputOpeningStage babyBearKeySwitchKnownInputOpening
  babyBearKeySwitchKnownInputQuery BabyBearKeySwitchProductOpening) in
/-- The final key switch's known-input stage admits the opening-fuel
simulation with the deployed final-source geometry. -/
theorem keySwitchKnownInput_stage (world : World) (mask : Fin 1024 → BabyBear)
    (parameters : BatchParameters) (fieldFuel fuel : ℕ) (enough : 2 ^ 16 ≤ fuel)
    (root : Digest) (opening : BabyBearKeySwitchProductOpening)
    (calibration : NativeBabyBearLookupTerminal.SourceBatchCalibration .finalSource parameters) :
    NativeBabyBearPbsExecution.StageFuelSimulation babyBearModulus world
      (babyBearKeySwitchKnownInputOpeningStage mask parameters fieldFuel (2 ^ 16) root opening)
      (babyBearKeySwitchKnownInputOpeningStage mask parameters fieldFuel fuel root opening) := by
  intro parent
  change Simulates world _ _
  unfold babyBearKeySwitchKnownInputOpeningStage
  dsimp only
  unfold babyBearKeySwitchKnownInputOpening
  apply Simulates.before
  cases (run (babyBearKeySwitchKnownInputQuery fieldFuel 8 parent) world).run.1 with
  | none => exact Simulates.same _ _
  | some prepared =>
    obtain ⟨query, reached⟩ := prepared
    intro returned accepted
    apply single world parameters fuel enough _ _ opening.responses reached root opening.columns _ returned accepted
    intro geometry built
    rw [calibration.built] at built
    cases Option.some.inj built
    exact NativeFieldSuspensionRate.babyBear_opening_count_le .finalSource

open NativeBabyBearSingleOpening (HelperOpening verifyHelperLoop) in
private theorem helperLoop (world : World) (parameters : BatchParameters) (fuel : ℕ) (enough : 2 ^ 16 ≤ fuel)
    (query : RawQuery) (items : List HelperOpening) (parent : Transcript)
    (bounded : ∀ g, NativeBrakedownParameters.build NativeGoldBlockCode.description parameters = some g →
      g.randomCount.val ≤ 36864) :
    Simulates world (verifyHelperLoop parameters (2 ^ 16) query items parent)
      (verifyHelperLoop parameters fuel query items parent) := by
  induction items generalizing parent with
  | nil => exact Simulates.same _ _
  | cons item rest ih =>
    intro returned accepted
    rw [verifyHelperLoop, OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
    let opening := fun budget => NativeBabyBearSingleOpening.verifyFromParametersTranscript parameters budget
      query item.claim item.responses parent item.root item.columns
    cases reached : (run (opening fuel) world).run.1 with
    | none =>
      rw [show (run (NativeBabyBearSingleOpening.verifyFromParametersTranscript parameters fuel
        query item.claim item.responses parent item.root item.columns) world).run.1 = none from reached] at accepted
      contradiction
    | some middle =>
      rw [show (run (NativeBabyBearSingleOpening.verifyFromParametersTranscript parameters fuel
        query item.claim item.responses parent item.root item.columns) world).run.1 = some middle from reached] at accepted
      rcases single world parameters fuel enough query item.claim item.responses parent item.root item.columns
        bounded middle reached with reproduced | suspended
      · rcases ih middle returned accepted with finished | stopped
        · left
          rw [verifyHelperLoop, OracleProgram.run_bind, ObservationReplay.run_bind, reproduced]
          exact finished
        · exact Or.inr (ObservedFieldSuspension.of_sublist stopped (by
            rw [verifyHelperLoop, OracleProgram.run_bind, ObservationReplay.run_bind, reproduced]
            exact List.sublist_append_right _ _))
      · exact Or.inr (ObservedFieldSuspension.of_sublist suspended (by
          rw [verifyHelperLoop, OracleProgram.run_bind, ObservationReplay.run_bind]
          exact List.sublist_append_left _ _))

open NativeBabyBearBatchTranscript (SourceOpening verifySourceLoop sourceQueries sourceClaims sourceRoot) in
private theorem sourceLoop (world : World) (state : NativeDeferredOpeningBatch.State)
    (parameters : Fin state.sources.val.length → BatchParameters) (fuel : ℕ) (enough : 2 ^ 16 ≤ fuel)
    (groups : List (Fin (NativeSourceRegistry.groupCount state.sources))) (items : List SourceOpening)
    (parent : Transcript)
    (bounded : ∀ slot g, NativeBrakedownParameters.build NativeGoldBlockCode.description (parameters slot) = some g →
      g.randomCount.val ≤ 36864) :
    Simulates world (verifySourceLoop state parameters (2 ^ 16) groups items parent)
      (verifySourceLoop state parameters fuel groups items parent) := by
  induction groups generalizing items parent with
  | nil => cases items <;> exact Simulates.same _ _
  | cons group rest ih =>
    cases items with
    | nil => exact Simulates.same _ _
    | cons item items =>
      unfold verifySourceLoop
      split
      · rename_i queries claims _ _
        apply Simulates.chain
        · exact batch world _ fuel enough queries claims item.responses parent (sourceRoot state group)
            item.columns (bounded _)
        · intro next
          exact ih items next
      · exact Simulates.same _ _

open NativeBabyBearBatchTranscript (SourceOpening verifyLookupSources verifySourceRegistry collectSourceClaims) in
private theorem lookupSources (world : World) (state : NativeDeferredOpeningBatch.State)
    (parameters : ℕ → BatchParameters) (fuel : ℕ) (enough : 2 ^ 16 ≤ fuel)
    (requests : NativePrefixCodec.Vector NativeLookupRequestWire.Request) (query : RawQuery)
    (values : NativePrefixCodec.Vector Row) (items : List SourceOpening)
    (bounded : ∀ slot g, NativeBrakedownParameters.build NativeGoldBlockCode.description (parameters slot) = some g →
      g.randomCount.val ≤ 36864) :
    Simulates world (verifyLookupSources state parameters (2 ^ 16) requests query values items)
      (verifyLookupSources state parameters fuel requests query values items) := by
  unfold verifyLookupSources
  apply Simulates.before
  cases (run (collectSourceClaims state parameters requests query values) world).run.1 with
  | none => exact Simulates.same _ _
  | some progress =>
    simp only [Option.elim_some, verifySourceRegistry]
    split
    · exact Simulates.same _ _
    · apply sourceLoop world _ _ fuel enough
      exact fun slot => bounded slot.val

open NativeBabyBearBatchTranscript (SourceOpening verifySharedLookupOpenings) in
open NativeBabyBearSingleOpening (checkedHelperItems verifySharedHelpers) in
/-- Increasing both comparison opening allowances either reproduces the
accepted transcript or leaves a suspended request in the capped opening log. -/
theorem sharedLookupOpenings (world : World) (helper : BatchParameters) (helperFuel sourceFuel : ℕ)
    (helperEnough : 2 ^ 16 ≤ helperFuel) (sourceEnough : 2 ^ 16 ≤ sourceFuel)
    (helperQuery : RawQuery) (repetitions : List ℕ) (roots : List Digest) (helperClaims : List Row)
    (helpers : List (NativeBabyBearSingleOpening.Responses × List Column))
    (state : NativeDeferredOpeningBatch.State) (parameters : ℕ → BatchParameters)
    (requests : NativePrefixCodec.Vector NativeLookupRequestWire.Request) (sourceQuery : RawQuery)
    (sourceValues : NativePrefixCodec.Vector Row) (openings : List SourceOpening)
    (helperBound : ∀ g, NativeBrakedownParameters.build NativeGoldBlockCode.description helper = some g →
      g.randomCount.val ≤ 36864)
    (sourceBound : ∀ slot g, NativeBrakedownParameters.build NativeGoldBlockCode.description (parameters slot) = some g →
      g.randomCount.val ≤ 36864)
    (returned : Transcript)
    (accepted : (run (verifySharedLookupOpenings helper helperFuel helperQuery repetitions roots helperClaims helpers
      state parameters sourceFuel requests sourceQuery sourceValues openings) world).run.1 = some returned) :
    let capped := verifySharedLookupOpenings helper (2 ^ 16) helperQuery repetitions roots helperClaims helpers
      state parameters (2 ^ 16) requests sourceQuery sourceValues openings
    (run capped world).run.1 = some returned ∨ world ∈ ObservedFieldSuspension capped babyBearModulus := by
  revert returned
  change Simulates world _ _
  unfold verifySharedLookupOpenings
  apply Simulates.chain
  · unfold verifySharedHelpers
    split
    · exact Simulates.same _ _
    · exact helperLoop world helper helperFuel helperEnough helperQuery _ state.parent helperBound
  · intro parent
    exact lookupSources world { state with parent := parent } parameters sourceFuel sourceEnough
      requests sourceQuery sourceValues openings sourceBound

open NativeBabyBearLookupRegistry (Invocation Source prepare) in
open NativeBabyBearLookupChild (wireRequests) in
/-- The registered comparison stage simulates changes to its helper and
source opening allowances, with the algebra child held at the same budget. -/
theorem registered_stage (world : World) (call : Invocation)
    (helperRole sourceRole : NativeBrakedownCalibration.Role)
    (helperEnough : 2 ^ 16 ≤ call.helperFuel) (sourceEnough : 2 ^ 16 ≤ call.sourceFuel)
    (helperBound : ∀ g, NativeBrakedownParameters.build NativeGoldBlockCode.description call.helper = some g →
      g.randomCount.val ≤ 36864)
    (sourceBound : ∀ source ∈ call.registry.val, ∀ g,
      NativeBrakedownParameters.build NativeGoldBlockCode.description source.parameters = some g →
      g.randomCount.val ≤ 36864) :
    NativeBabyBearPbsExecution.StageFuelSimulation babyBearModulus world
      (({ call with helperFuel := 2 ^ 16, sourceFuel := 2 ^ 16 } : Invocation).stage helperRole sourceRole)
      (call.stage helperRole sourceRole) := by
  intro parent
  change Simulates world _ _
  unfold Invocation.stage Invocation.program NativeBabyBearLookupRegistry.verify
  dsimp only
  apply Simulates.before
  cases (run (prepare call.params call.helper call.registry call.data call.helpers.length parent) world).run.1 with
  | none => exact Simulates.same _ _
  | some state =>
    simp only [Option.elim_some, NativeBabyBearLookupChild.verify]
    split
    · exact Simulates.same _ _
    · apply Simulates.before
      cases (run (NativeBabyBearLookupChild.program call.params call.data state.parent) world).run.1 with
      | none => exact Simulates.same _ _
      | some finished =>
        intro returned accepted
        apply sharedLookupOpenings world call.helper call.helperFuel call.sourceFuel helperEnough sourceEnough
          _ _ _ _ _ _ _ _ _ _ _ helperBound _ returned accepted
        intro slot geometry built
        cases selected : call.registry.val[slot]? with
        | none =>
          simp only [selected, Option.map_none, Option.getD_none] at built
          exact helperBound geometry built
        | some source =>
          simp only [selected, Option.map_some, Option.getD_some] at built
          exact sourceBound source (List.mem_of_getElem? selected) geometry built

end FormalProof4FHE.HasteBoots.NativeBabyBearOpeningFuel
