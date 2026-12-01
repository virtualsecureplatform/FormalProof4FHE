module

public import FormalProof4FHE.HasteBoots.NativeBabyBearLookupPrelude
public import FormalProof4FHE.HasteBoots.NativeBabyBearPbsExecution
import FormalProof4FHE.HasteBoots.NativeProgramComposition

@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeBabyBearAlgebraFuel

open NativeFields (babyBearModulus)
open NativeExtensionFields (BabyBear6 babyBearBasis)
open NativeTranscript (Transcript)
open NativeRootMessage (Digest)
open NativeUsizeMessage (Usize)
open InputIndexedOracle (World)
open OracleProgram (run)
open NativeBabyBearLookupPrelude (Request prepare schedule Ready assemble)

private theorem batch_stopped (world : World) (machine : NativeLookupBatch.Machine babyBearModulus BabyBear6)
    (fuel : ℕ) (next : Transcript) (done : machine.control = .finished next) :
    NativeLookupBatch.execute babyBearBasis 31 fuel machine world = (machine, []) := by
  induction fuel with
  | zero => rfl
  | succ fuel ih => simp only [NativeLookupBatch.execute, NativeLookupBatch.tickExecute, done, ih, List.nil_append]

/-- Extra ticks preserve the exact completed batch, including rejected
reciprocal draws and the original byte log. -/
theorem batch_stable (world : World) (machine : NativeLookupBatch.Machine babyBearModulus BabyBear6)
    (first extra : ℕ) (next : Transcript)
    (done : (run (NativeLookupBatch.steps babyBearBasis 31 first machine) world).run.1.control = .finished next) :
    (run (NativeLookupBatch.steps babyBearBasis 31 (first + extra) machine) world).run =
    (run (NativeLookupBatch.steps babyBearBasis 31 first machine) world).run := by
  rw [NativeLookupBatch.run_steps] at done
  simp only [NativeLookupBatch.run_steps, NativeLookupBatch.execute_add,
    batch_stopped world _ extra next done, List.append_nil]

theorem equality_stable (world : World) (n first extra : ℕ) (parent : Transcript)
    (roots : List Digest) (fits : roots.length < 2 ^ 64)
    (done : (run (NativeLookupEquality.request babyBearBasis 31 n first parent roots fits) world).run.1.remaining = 0) :
    (run (NativeLookupEquality.request babyBearBasis 31 n (first + extra) parent roots fits) world).run =
    (run (NativeLookupEquality.request babyBearBasis 31 n first parent roots fits) world).run := by
  rw [NativeLookupEquality.request_add]
  simp only [NativeLookupEquality.run_steps, NativeLookupEquality.execute_complete babyBearBasis 31 extra _ world done,
    List.append_nil]
  rfl

private theorem prepare_eq_of_complete (n : Usize) (requests : NativePrefixCodec.Vector Request)
    (roots : NativePrefixCodec.Vector Digest) (lookupFuel equalityFuel lookupExtra equalityExtra : ℕ)
    (parent : Transcript) (world : World) (next : Transcript)
    (finished : (run (NativeLookupBatch.steps babyBearBasis 31 lookupFuel
      (NativeLookupBatch.initial (schedule requests) parent)) world).run.1.control = .finished next)
    (done : (run (NativeLookupEquality.request babyBearBasis 31 n.val equalityFuel
      next roots.val roots.property) world).run.1.remaining = 0) :
    (run (prepare n requests roots (lookupFuel + lookupExtra) (equalityFuel + equalityExtra) parent) world).run =
    (run (prepare n requests roots lookupFuel equalityFuel parent) world).run := by
  have batch := batch_stable world (NativeLookupBatch.initial (schedule requests) parent)
    lookupFuel lookupExtra next finished
  have equality := equality_stable world n.val equalityFuel equalityExtra next roots.val roots.property done
  unfold prepare
  split
  · simp only [OracleProgram.run_bind, ObservationReplay.run_bind]
    rw [batch, finished]
    simp only [OracleProgram.run_bind, ObservationReplay.run_bind, equality]
  · rfl

/-- Once the actual prelude accepts, increasing either analysis allowance
replays its output and log exactly. -/
theorem prepare_stable (n : Usize) (requests : NativePrefixCodec.Vector Request)
    (roots : NativePrefixCodec.Vector Digest) (lookupFuel equalityFuel lookupExtra equalityExtra : ℕ)
    (parent : Transcript) (world : World) (ready : Ready)
    (accepted : (run (prepare n requests roots lookupFuel equalityFuel parent) world).run.1 = some ready) :
    (run (prepare n requests roots (lookupFuel + lookupExtra) (equalityFuel + equalityExtra) parent) world).run =
    (run (prepare n requests roots lookupFuel equalityFuel parent) world).run := by
  obtain ⟨next, finished, _, built⟩ :=
    NativeBabyBearLookupPrelude.prepare_origin n requests roots lookupFuel equalityFuel parent world ready accepted
  have done : (run (NativeLookupEquality.request babyBearBasis 31 n.val equalityFuel
      next roots.val roots.property) world).run.1.remaining = 0 := by
    by_contra unfinished
    unfold assemble at built
    dsimp only at built
    rw [ite_eq_left unfinished] at built
    contradiction
  exact prepare_eq_of_complete n requests roots lookupFuel equalityFuel lookupExtra equalityExtra
    parent world next finished done

/-- A successful larger prelude either replays the capped packet or reaches
one of the two actual incomplete sampler states in the capped prelude. -/
theorem prepare_fuel_transfer (n : Usize) (requests : NativePrefixCodec.Vector Request)
    (roots : NativePrefixCodec.Vector Digest) (lookupFuel equalityFuel lookupExtra equalityExtra : ℕ)
    (parent : Transcript) (world : World) (ready : Ready)
    (accepted : (run (prepare n requests roots (lookupFuel + lookupExtra) (equalityFuel + equalityExtra) parent)
      world).run.1 = some ready) :
    let machine := (run (NativeLookupBatch.steps babyBearBasis 31 lookupFuel
      (NativeLookupBatch.initial (schedule requests) parent)) world).run.1
    (run (prepare n requests roots lookupFuel equalityFuel parent) world).run.1 = some ready ∨
      (∀ next, machine.control ≠ .finished next) ∨
      ∃ next, machine.control = .finished next ∧
        (run (NativeLookupEquality.request babyBearBasis 31 n.val equalityFuel
          next roots.val roots.property) world).run.1.remaining ≠ 0 := by
  intro machine
  cases finished : machine.control with
  | ready todo transcript => exact Or.inr (Or.inl (by intro next; simp))
  | sampling job todo selection => exact Or.inr (Or.inl (by intro next; simp))
  | finished next =>
    by_cases done : (run (NativeLookupEquality.request babyBearBasis 31 n.val equalityFuel
        next roots.val roots.property) world).run.1.remaining = 0
    · have same := prepare_eq_of_complete n requests roots lookupFuel equalityFuel lookupExtra equalityExtra
        parent world next finished done
      exact Or.inl ((congrArg Prod.fst same).symm.trans accepted)
    · exact Or.inr (Or.inr ⟨next, rfl, done⟩)


open NativeBabyBearScalarBatch (Proof Terminal roundStep roundBytes roundMessages checkRound) in
open NativeScalarBatchWire (roundLabel challengeLabel) in
private theorem scalarRound_at (proof : Proof) (cap fuel round : ℕ) (enough : cap ≤ fuel)
    (prior returned : Terminal) (world : World)
    (accepted : (run (roundStep proof fuel round prior) world).run.1 = some returned) :
    (run (roundStep proof cap round prior) world).run.1 = some returned ∨
      ∃ parent label pending,
        let sampler := NativeFieldVector.request babyBearModulus cap parent label 6
        (run sampler world).run.1 = .suspended pending ∧
          (run sampler world).run.2.Sublist (run (roundStep proof cap round prior) world).run.2 := by
  unfold roundStep at accepted ⊢
  by_cases fit : round < 2 ^ 64
  · rw [dite_eq_left fit] at accepted ⊢
    cases read : roundMessages ⟨round, fit⟩ proof with
    | none =>
      rw [read] at accepted
      contradiction
    | some messages =>
      rw [read] at accepted
      dsimp only at accepted ⊢
      by_cases checked : checkRound messages prior.expected = true
      · rw [ite_eq_left checked] at accepted ⊢
        let bound := NativeTranscript.appendBytes prior.transcript roundLabel (roundBytes ⟨round, fit⟩ messages)
        let sample := fun budget => TypedFieldRequest.extension babyBearModulus 6 31 budget bound .scalar challengeLabel 1
        rw [← NativeProgramComposition.bind_assoc, OracleProgram.run_bind, ObservationReplay.run_bind,
          TypedFieldRequest.drive_scalar] at accepted
        cases capped : (run (sample cap) world).run.1 with
        | suspended pending =>
          right
          let parent := NativeExtensionRequest.prepare (TypedFieldRequest.prepare bound .scalar) 6 31
          have requestEq : NativeFieldVector.request babyBearModulus cap parent challengeLabel 6 =
              sample cap := rfl
          refine ⟨parent, challengeLabel, pending, ?_, ?_⟩
          · rw [requestEq]
            exact capped
          · rw [requestEq, ← NativeProgramComposition.bind_assoc, OracleProgram.run_bind,
              ObservationReplay.run_bind, TypedFieldRequest.drive_scalar]
            exact List.sublist_append_left _ _
        | finished state next =>
          have packet : (run (sample cap) world).run =
              (.finished state next, (run (sample cap) world).run.2) := Prod.ext capped rfl
          have larger := congrArg Prod.fst ((NativeFieldFuelLimit.typedExtension_stable babyBearModulus
            6 31 bound .scalar challengeLabel 1) cap fuel world state next _ enough packet)
          dsimp only [sample] at capped
          dsimp only at larger
          rw [larger] at accepted
          left
          rw [← NativeProgramComposition.bind_assoc, OracleProgram.run_bind, ObservationReplay.run_bind,
            TypedFieldRequest.drive_scalar, capped]
          exact accepted
      · rw [ite_eq_right checked] at accepted
        contradiction
  · rw [dite_eq_right fit] at accepted
    contradiction


open NativeBabyBearScalarBatch (Proof Terminal roundStep) in
open NativeBabyBearPbsExecution (ObservedFieldSuspension) in
/-- A scalar round either reproduces its larger accepted terminal or
exposes the capped six-coefficient request. -/
theorem scalarRound (proof : Proof) (fuel round : ℕ) (enough : 2 ^ 16 ≤ fuel)
    (prior returned : Terminal) (world : World)
    (accepted : (run (roundStep proof fuel round prior) world).run.1 = some returned) :
    (run (roundStep proof (2 ^ 16) round prior) world).run.1 = some returned ∨
      world ∈ ObservedFieldSuspension (roundStep proof (2 ^ 16) round prior) babyBearModulus := by
  rcases scalarRound_at proof (2 ^ 16) fuel round enough prior returned world accepted with
    reproduced | ⟨parent, label, pending, suspended, logged⟩
  · exact Or.inl reproduced
  · exact Or.inr ⟨6, by decide, parent, label, pending, suspended, logged⟩

open NativeBabyBearScalarBatch (Proof Terminal verifyRounds roundStep) in
open NativeBabyBearPbsExecution (ObservedFieldSuspension) in
/-- The scalar round loop retains whichever capped request prevents it
from reproducing the larger accepted terminal state. -/
theorem scalarRounds (proof : Proof) (fuel count round : ℕ) (enough : 2 ^ 16 ≤ fuel)
    (prior returned : Terminal) (world : World)
    (accepted : (run (verifyRounds proof fuel count round prior) world).run.1 = some returned) :
    (run (verifyRounds proof (2 ^ 16) count round prior) world).run.1 = some returned ∨
      world ∈ ObservedFieldSuspension (verifyRounds proof (2 ^ 16) count round prior) babyBearModulus := by
  induction count generalizing round prior with
  | zero => exact Or.inl accepted
  | succ count ih =>
    rw [verifyRounds, OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
    cases reached : (run (roundStep proof fuel round prior) world).run.1 with
    | none =>
      rw [reached] at accepted
      contradiction
    | some middle =>
      rw [reached] at accepted
      rcases scalarRound proof fuel round enough prior middle world reached with reproduced | stopped
      · rcases ih (round + 1) middle accepted with finished | later
        · left
          rw [verifyRounds, OracleProgram.run_bind, ObservationReplay.run_bind, reproduced]
          exact finished
        · exact Or.inr (ObservedFieldSuspension.of_sublist later (by
            rw [verifyRounds, OracleProgram.run_bind, ObservationReplay.run_bind, reproduced]
            exact List.sublist_append_right _ _))
      · exact Or.inr (ObservedFieldSuspension.of_sublist stopped (by
          rw [verifyRounds, OracleProgram.run_bind, ObservationReplay.run_bind]
          exact List.sublist_append_left _ _))

open NativeBabyBearScalarBatch (Statement Proof Terminal verify) in
open NativeBabyBearPbsExecution (ObservedFieldSuspension) in
/-- Preflight is common to both scalar verifiers. The capped execution
therefore either reaches the same terminal or exposes a suspension. -/
theorem scalarVerify (statement : Statement) (proof : Proof) (fuel : ℕ) (enough : 2 ^ 16 ≤ fuel)
    (parent : Transcript) (returned : Terminal) (world : World)
    (accepted : (run (verify statement proof fuel parent) world).run.1 = some returned) :
    (run (verify statement proof (2 ^ 16) parent) world).run.1 = some returned ∨
      world ∈ ObservedFieldSuspension (verify statement proof (2 ^ 16) parent) babyBearModulus := by
  unfold verify at accepted ⊢
  split at accepted
  · rename_i checked
    rw [ite_eq_left checked]
    split at accepted
    · contradiction
    next first named =>
      exact scalarRounds proof fuel _ 0 enough _ returned world accepted
  · contradiction

open NativeBabyBearScalarBatch (Statement Proof Terminal verify) in
open NativeBabyBearLookupTerminal (prepareOpeningInputs Job) in
open NativeBabyBearLookupProjection (OpeningInputs) in
open NativeBabyBearColumnAuthentication (Row) in
open NativeFieldWire (BabyExtension) in
open NativeBabyBearPbsExecution (ObservedFieldSuspension) in
/-- The terminal projection carries the scalar-loop simulation through the
actual lookup opening-input checks. -/
theorem scalarOpeningInputs (statement : Statement) (proof : Proof) (fuel : ℕ) (enough : 2 ^ 16 ≤ fuel)
    (parent : Transcript) (helperPadding sourcePadding sourceVars : ℕ)
    (helperFits : (6 + helperPadding) * (6 + helperPadding) < 2 ^ 64)
    (sourceFits : (6 + sourcePadding) * (6 + sourcePadding) < 2 ^ 64)
    (jobs : List Job) (advertised : List BabyExtension) (values : List Row)
    (returned : Terminal × OpeningInputs (6 + sourcePadding)) (world : World)
    (accepted : (run (prepareOpeningInputs statement proof fuel parent helperPadding sourcePadding sourceVars
      helperFits sourceFits jobs advertised values) world).run.1 = some returned) :
    let capped := prepareOpeningInputs statement proof (2 ^ 16) parent helperPadding sourcePadding sourceVars
      helperFits sourceFits jobs advertised values
    (run capped world).run.1 = some returned ∨ world ∈ ObservedFieldSuspension capped babyBearModulus := by
  intro capped
  rw [prepareOpeningInputs, OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
  cases reached : (run (verify statement proof fuel parent) world).run.1 with
  | none =>
    rw [reached] at accepted
    contradiction
  | some terminal =>
    rw [reached] at accepted
    rcases scalarVerify statement proof fuel enough parent terminal world reached with reproduced | stopped
    · left
      unfold capped
      rw [prepareOpeningInputs, OracleProgram.run_bind, ObservationReplay.run_bind, reproduced]
      exact accepted
    · exact Or.inr (ObservedFieldSuspension.of_sublist stopped (by
        unfold capped
        rw [prepareOpeningInputs, OracleProgram.run_bind, ObservationReplay.run_bind]
        exact List.sublist_append_left _ _))

/-- The two sampler cutoffs before the scalar verifier starts. -/
def PreludeCutoff (n : Usize) (requests : NativePrefixCodec.Vector Request)
    (roots : NativePrefixCodec.Vector Digest) (lookupFuel equalityFuel : ℕ)
    (parent : Transcript) (world : World) : Prop :=
  let machine := (run (NativeLookupBatch.steps babyBearBasis 31 lookupFuel
    (NativeLookupBatch.initial (schedule requests) parent)) world).run.1
  (∀ next, machine.control ≠ .finished next) ∨
    ∃ next, machine.control = .finished next ∧
      (run (NativeLookupEquality.request babyBearBasis 31 n.val equalityFuel
        next roots.val roots.property) world).run.1.remaining ≠ 0

open NativeBabyBearScalarBatch (Proof Terminal) in
open NativeBabyBearLookupProjection (OpeningInputs) in
open NativeBabyBearColumnAuthentication (Row) in
open NativeFieldWire (BabyExtension) in
open NativeBabyBearPbsExecution (ObservedFieldSuspension) in
/-- The actual algebra prelude and scalar terminal yield the same opening
inputs at the capped budgets, unless one of their samplers reaches its cap. -/
theorem openingInputs_fuel_transfer (n : Usize) (requests : NativePrefixCodec.Vector Request)
    (roots : NativePrefixCodec.Vector Digest) (lookupFuel equalityFuel lookupExtra equalityExtra scalarFuel : ℕ)
    (scalarEnough : 2 ^ 16 ≤ scalarFuel) (parent : Transcript)
    (proof : Proof) (helperPadding sourcePadding sourceVars : ℕ)
    (helperFits : (6 + helperPadding) * (6 + helperPadding) < 2 ^ 64)
    (sourceFits : (6 + sourcePadding) * (6 + sourcePadding) < 2 ^ 64)
    (advertised : List BabyExtension) (values : List Row)
    (returned : Terminal × OpeningInputs (6 + sourcePadding)) (world : World)
    (accepted : (run (NativeBabyBearLookupPrelude.prepareOpeningInputs n requests roots
      (lookupFuel + lookupExtra) (equalityFuel + equalityExtra) scalarFuel parent proof
      helperPadding sourcePadding sourceVars helperFits sourceFits advertised values) world).run.1 = some returned) :
    let capped := NativeBabyBearLookupPrelude.prepareOpeningInputs n requests roots lookupFuel equalityFuel (2 ^ 16)
      parent proof helperPadding sourcePadding sourceVars helperFits sourceFits advertised values
    (run capped world).run.1 = some returned ∨
      PreludeCutoff n requests roots lookupFuel equalityFuel parent world ∨
      world ∈ ObservedFieldSuspension capped babyBearModulus := by
  intro capped
  rw [NativeBabyBearLookupPrelude.prepareOpeningInputs, OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
  cases reached : (run (prepare n requests roots (lookupFuel + lookupExtra) (equalityFuel + equalityExtra) parent)
      world).run.1 with
  | none =>
    rw [reached] at accepted
    contradiction
  | some ready =>
    rw [reached] at accepted
    rcases prepare_fuel_transfer n requests roots lookupFuel equalityFuel lookupExtra equalityExtra
      parent world ready reached with reproduced | cutoff
    · rcases scalarOpeningInputs ready.statement proof scalarFuel scalarEnough ready.transcript helperPadding
        sourcePadding sourceVars helperFits sourceFits ready.jobs advertised values returned world accepted with
        terminal | suspended
      · left
        unfold capped
        rw [NativeBabyBearLookupPrelude.prepareOpeningInputs, OracleProgram.run_bind, ObservationReplay.run_bind, reproduced]
        exact terminal
      · exact Or.inr (Or.inr (ObservedFieldSuspension.of_sublist suspended (by
          unfold capped
          rw [NativeBabyBearLookupPrelude.prepareOpeningInputs, OracleProgram.run_bind, ObservationReplay.run_bind, reproduced]
          exact List.sublist_append_right _ _)))
    · exact Or.inr (Or.inl cutoff)

open NativeBabyBearLookupChild (Parameters Data Finished afterChild terminalBytes) in
open NativeSharedLookupChild (terminalLabel) in
open NativeBabyBearPbsExecution (ObservedFieldSuspension) in
/-- After the child has been forked, a larger accepting algebra verifier
either returns the same opening inputs and parent or exposes a capped sampler. -/
theorem afterChild_fuel_transfer (params : Parameters) (data : Data) (lookupExtra equalityExtra scalarFuel : ℕ)
    (scalarEnough : 2 ^ 16 ≤ scalarFuel) (parent : Transcript) (child : TypedTranscriptChild.Child)
    (world : World) :
    let capped : Parameters := {params with scalarFuel := 2 ^ 16}
    let larger : Parameters := { params with
      lookupFuel := params.lookupFuel + lookupExtra
      equalityFuel := params.equalityFuel + equalityExtra
      scalarFuel := scalarFuel }
    ∀ returned : Finished larger,
    (run (afterChild larger data parent child) world).run.1 = some returned →
      (run (afterChild capped data parent child) world).run.1 =
        some (⟨returned.parent, returned.inputs⟩ : Finished capped) ∨
      (∃ bytes, child.bytes = some bytes ∧
        PreludeCutoff params.dimension data.requests data.roots params.lookupFuel params.equalityFuel bytes world) ∨
      world ∈ ObservedFieldSuspension (afterChild capped data parent child) babyBearModulus := by
  intro capped larger returned accepted
  unfold afterChild at accepted ⊢
  cases bytesAt : child.bytes with
  | none =>
    rw [bytesAt] at accepted
    cases child.binding <;> contradiction
  | some bytes =>
    rw [bytesAt] at accepted
    cases bindingAt : child.binding with
    | none =>
      rw [bindingAt] at accepted
      contradiction
    | some binding =>
      rw [bindingAt] at accepted
      dsimp only at accepted ⊢
      rw [OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
      let inputs := fun lookupFuel equalityFuel scalar =>
        NativeBabyBearLookupPrelude.prepareOpeningInputs params.dimension data.requests data.roots
          lookupFuel equalityFuel scalar bytes data.proof params.helperPadding params.sourcePadding
          params.sourceVariables params.helperFits params.sourceFits data.helperValues.val data.sourceValues.val
      have opened := openingInputs_fuel_transfer params.dimension data.requests data.roots params.lookupFuel
        params.equalityFuel lookupExtra equalityExtra scalarFuel scalarEnough bytes data.proof params.helperPadding
        params.sourcePadding params.sourceVariables params.helperFits params.sourceFits data.helperValues.val
        data.sourceValues.val
      cases computed : (run (inputs (params.lookupFuel + lookupExtra) (params.equalityFuel + equalityExtra)
          scalarFuel) world).run.1 with
      | none =>
        unfold inputs at computed
        rw [computed] at accepted
        contradiction
      | some result =>
        have reproduced := opened result world computed
        unfold inputs at computed
        rw [computed] at accepted
        rcases reproduced with reproduced | stopped | suspended
        · rcases result with ⟨terminal, input⟩
          left
          rw [OracleProgram.run_bind, ObservationReplay.run_bind, reproduced]
          simp only [OracleProgram.run_bind, ObservationReplay.run_bind] at accepted ⊢
          let done := (run (TypedTranscriptChild.finish (some parent)
            ⟨some (NativeTranscript.appendBytes terminal.transcript terminalLabel
              (terminalBytes data.sourceValues data.helperValues)), some binding⟩) world).run.1
          cases resultAt : done.outcome with
          | error err =>
            unfold done at resultAt
            rw [resultAt] at accepted
            contradiction
          | ok value =>
            cases value
            unfold done at resultAt
            rw [resultAt] at accepted
            cases parentAt : done.parent with
            | none =>
              unfold done at parentAt
              rw [parentAt] at accepted
              contradiction
            | some reached =>
              unfold done at parentAt
              rw [parentAt] at accepted
              cases Option.some.inj accepted
              rfl
        · exact Or.inr (Or.inl ⟨bytes, rfl, stopped⟩)
        · exact Or.inr (Or.inr (ObservedFieldSuspension.of_sublist suspended (by
            rw [OracleProgram.run_bind, ObservationReplay.run_bind]
            exact List.sublist_append_left _ _)))

open NativeBabyBearLookupChild (Parameters Data Finished program prepareParent) in
open NativeSharedLookupChild (childLabel childContext) in
open NativeBabyBearPbsExecution (ObservedFieldSuspension) in
/-- The child fork is the same at both budgets. Any prelude cutoff is
therefore tied to the actual child transcript reached by the registered lookup. -/
theorem child_fuel_transfer (params : Parameters) (data : Data) (lookupExtra equalityExtra scalarFuel : ℕ)
    (scalarEnough : 2 ^ 16 ≤ scalarFuel) (parent : Transcript) (world : World) :
    let capped : Parameters := {params with scalarFuel := 2 ^ 16}
    let larger : Parameters := { params with
      lookupFuel := params.lookupFuel + lookupExtra
      equalityFuel := params.equalityFuel + equalityExtra
      scalarFuel := scalarFuel }
    ∀ returned : Finished larger,
    (run (program larger data parent) world).run.1 = some returned →
      (run (program capped data parent) world).run.1 =
        some (⟨returned.parent, returned.inputs⟩ : Finished capped) ∨
      (∃ bytes, (run (TypedTranscriptChild.forkCore babyBearModulus 6 31
          (prepareParent parent data.requests data.flatFits) childLabel childContext) world).run.1.2.bytes = some bytes ∧
        PreludeCutoff params.dimension data.requests data.roots params.lookupFuel params.equalityFuel bytes world) ∨
      world ∈ ObservedFieldSuspension (program capped data parent) babyBearModulus := by
  intro capped larger returned accepted
  let fork := TypedTranscriptChild.forkCore babyBearModulus 6 31
    (prepareParent parent data.requests data.flatFits) childLabel childContext
  rw [program, OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
  cases forked : (run fork world).run.1 with
  | mk retained child =>
    unfold fork at forked
    rw [forked] at accepted
    rcases afterChild_fuel_transfer params data lookupExtra equalityExtra scalarFuel scalarEnough
      retained child world returned accepted with reproduced | cutoff | suspended
    · left
      rw [program, OracleProgram.run_bind, ObservationReplay.run_bind, forked]
      exact reproduced
    · obtain ⟨bytes, bytesAt, stopped⟩ := cutoff
      exact Or.inr (Or.inl ⟨bytes, bytesAt, stopped⟩)
    · exact Or.inr (Or.inr (ObservedFieldSuspension.of_sublist suspended (by
        rw [program, OracleProgram.run_bind, ObservationReplay.run_bind, forked]
        exact List.sublist_append_right _ _)))

end FormalProof4FHE.HasteBoots.NativeBabyBearAlgebraFuel
