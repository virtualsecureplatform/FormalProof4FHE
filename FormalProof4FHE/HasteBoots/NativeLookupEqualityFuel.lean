module

public import FormalProof4FHE.HasteBoots.NativeBabyBearAlgebraFuel

@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeLookupEqualityFuel

open NativeFields (babyBearModulus)
open NativeExtensionFields (BabyBear6 babyBearBasis)
open NativeLookupEquality (Machine execute tickExecute pointLabel steps)
open NativeFieldVector (State driveExecute)
open InputIndexedOracle (World)
open OracleProgram (run)

/-- A suspended vector drive has exactly the same state and log when its
candidate steps are run inside the native equality machine. -/
theorem active_suspended {count : ℕ} (fuel : ℕ) (world : World)
    (machine : Machine count BabyBear6) (field pending : State)
    (active : machine.active = some field) (remaining : machine.remaining ≠ 0)
    (suspended : (driveExecute babyBearModulus fuel field world).1 = .suspended pending) :
    execute babyBearBasis 31 fuel machine world =
      ({ machine with active := some pending }, (driveExecute babyBearModulus fuel field world).2) := by
  induction fuel generalizing machine field pending with
  | zero =>
    change (NativeFieldVector.finishExecute world field).1 = .suspended pending at suspended
    have same := NativeFieldVector.finish_state world field
    rw [suspended] at same
    change pending = field at same
    subst pending
    simp only [execute, driveExecute, NativeFieldVector.execute, List.nil_append]
    have noReceipt : (NativeFieldVector.finishExecute world field).2 = [] := by
      unfold NativeFieldVector.finishExecute at suspended ⊢
      split at suspended
      · contradiction
      · simp only [ite_eq_right (by assumption)]
    rcases machine with ⟨remaining, activeField, draws, transcript⟩
    change activeField = some field at active
    rw [active, noReceipt]
  | succ fuel ih =>
    have whole := NativeFieldVector.drive_add babyBearModulus 1 fuel field world
    rw [Nat.one_add] at whole
    have tag := congrArg Prod.fst whole
    cases first : (driveExecute babyBearModulus 1 field world).1 with
    | finished collected returned =>
      simp only [first, NativeFieldVector.resumeExecute] at tag
      rw [suspended] at tag
      contradiction
    | suspended updated =>
      simp only [first, NativeFieldVector.resumeExecute] at tag whole
      have tail : (driveExecute babyBearModulus fuel updated world).1 = .suspended pending :=
        tag.symm.trans suspended
      have resumed := ih { machine with active := some updated } updated pending rfl remaining tail
      simp only [execute, tickExecute, ite_eq_right remaining, active, first]
      rw [resumed]
      exact congrArg (fun log => ({ machine with active := some pending }, log)) (congrArg Prod.snd whole).symm

open NativeTranscript (Transcript) in
/-- A completed coefficient drive consumes a prefix of the available
equality ticks and advances exactly one point. Surplus ticks belong to the
next point, while the completed drive itself emits no additional bytes. -/
theorem active_finished {count : ℕ} (fuel : ℕ) (world : World)
    (machine : Machine count BabyBear6) (field collected : State) (returned : Transcript)
    (active : machine.active = some field) (remaining : machine.remaining ≠ 0)
    (pending : field.remaining ≠ 0)
    (finished : (driveExecute babyBearModulus fuel field world).1 = .finished collected returned) :
    ∃ used, 0 < used ∧ used ≤ fuel ∧
      execute babyBearBasis 31 used machine world =
        (⟨machine.remaining - 1, none,
          machine.draws ++ [⟨TypedFieldVector.value babyBearBasis count collected.values, collected⟩], returned⟩,
          (driveExecute babyBearModulus fuel field world).2) := by
  induction fuel generalizing machine field with
  | zero =>
    change (NativeFieldVector.finishExecute world field).1 = .finished collected returned at finished
    simp only [NativeFieldVector.finishExecute, ite_eq_right pending] at finished
    contradiction
  | succ fuel ih =>
    have whole := NativeFieldVector.drive_add babyBearModulus 1 fuel field world
    rw [Nat.one_add] at whole
    cases first : (driveExecute babyBearModulus 1 field world).1 with
    | finished firstState firstNext =>
      simp only [first, NativeFieldVector.resumeExecute, List.append_nil] at whole
      have equal := (congrArg Prod.fst whole).symm.trans finished
      cases equal
      refine ⟨1, by omega, by omega, ?_⟩
      simp only [execute, tickExecute, ite_eq_right remaining, active, first, List.append_nil]
      exact congrArg (fun log => (_, log)) (congrArg Prod.snd whole).symm
    | suspended updated =>
      simp only [first, NativeFieldVector.resumeExecute] at whole
      have later : (driveExecute babyBearModulus fuel updated world).1 = .finished collected returned :=
        (congrArg Prod.fst whole).symm.trans finished
      have still : updated.remaining ≠ 0 := by
        have status := NativeFieldVector.finish_status world
          (NativeFieldVector.execute babyBearModulus 1 field world).1
        change NativeFieldVector.StatusValid (driveExecute babyBearModulus 1 field world).1 at status
        rw [first] at status
        exact status
      obtain ⟨used, positive, bounded, ran⟩ :=
        ih { machine with active := some updated } updated rfl remaining still later
      refine ⟨used + 1, by omega, by omega, ?_⟩
      simp only [execute, tickExecute, ite_eq_right remaining, active, first]
      rw [ran]
      exact congrArg (fun log => (_, log)) (congrArg Prod.snd whole).symm

open NativeTranscript (Transcript) in
open NativeBabyBearPbsExecution (ObservedFieldSuspension) in
/-- After the equality machine starts a fresh point, a capped suspended
extension request is observable in that machine's own log. -/
theorem fresh_point_suspension {count : ℕ} (machine : Machine count BabyBear6) (world : World)
    (inactive : machine.active = none) (remaining : machine.remaining ≠ 0)
    (countBound : count * 6 ≤ 36864) (pending : State)
    (suspended : (run (TypedFieldRequest.extension babyBearModulus 6 31 (2 ^ 16)
      machine.transcript .vector pointLabel count) world).run.1 = .suspended pending) :
    world ∈ ObservedFieldSuspension (steps babyBearBasis 31 (2 ^ 16 + 1) machine) babyBearModulus := by
  let parent := NativeExtensionRequest.prepare (TypedFieldRequest.prepare machine.transcript .vector) 6 31
  let raw := NativeFieldVector.request babyBearModulus (2 ^ 16) parent pointLabel (count * 6)
  have rawEq : raw = TypedFieldRequest.extension babyBearModulus 6 31 (2 ^ 16)
      machine.transcript .vector pointLabel count := rfl
  refine ⟨count * 6, countBound, parent, pointLabel, pending, ?_, ?_⟩
  · change (run raw world).run.1 = .suspended pending
    rw [rawEq]
    exact suspended
  · change (run raw world).run.2.Sublist _
    rw [rawEq, ← TypedFieldVector.drive_vector, OracleProgram.run_bind, ObservationReplay.run_bind,
      TypedFieldVector.run_begin, NativeFieldVector.run_drive, NativeLookupEquality.run_steps]
    let started := TypedFieldVector.beginExecute babyBearModulus 6 31 count machine.transcript pointLabel
    have stopped : (driveExecute babyBearModulus (2 ^ 16) started.1 world).1 = .suspended pending := by
      rw [← TypedFieldVector.drive_vector, OracleProgram.run_bind, ObservationReplay.run_bind,
        TypedFieldVector.run_begin, NativeFieldVector.run_drive] at suspended
      exact suspended
    have same := active_suspended (2 ^ 16) world { machine with active := some started.1 } started.1 pending
      rfl remaining stopped
    rw [execute]
    simp only [tickExecute, ite_eq_right remaining, inactive]
    change (started.2 ++ (driveExecute babyBearModulus (2 ^ 16) started.1 world).2).Sublist
      (started.2 ++ (execute babyBearBasis 31 (2 ^ 16) { machine with active := some started.1 } world).2)
    rw [same]

open NativeBabyBearPbsExecution (ObservedFieldSuspension) in
/-- If a reached equality point suspends at the coefficient cap, the
witness remains in the enclosing equality run, including any later ticks. -/
theorem reached_point_suspension {count : ℕ} (initial : Machine count BabyBear6) (world : World)
    (earlier extra : ℕ) (countBound : count * 6 ≤ 36864) (pending : State) :
    let reached := (execute babyBearBasis 31 earlier initial world).1
    reached.active = none →
    reached.remaining ≠ 0 →
    (run (TypedFieldRequest.extension babyBearModulus 6 31 (2 ^ 16)
      reached.transcript .vector pointLabel count) world).run.1 = .suspended pending →
    world ∈ ObservedFieldSuspension
      (steps babyBearBasis 31 (earlier + ((2 ^ 16 + 1) + extra)) initial) babyBearModulus := by
  intro reached inactive remaining suspended
  have witness := fresh_point_suspension reached world inactive remaining countBound pending suspended
  apply ObservedFieldSuspension.of_sublist witness
  simp only [NativeLookupEquality.run_steps]
  rw [NativeLookupEquality.execute_add babyBearBasis 31 earlier ((2 ^ 16 + 1) + extra)]
  dsimp only
  rw [NativeLookupEquality.execute_add babyBearBasis 31 (2 ^ 16 + 1) extra]
  change (execute babyBearBasis 31 (2 ^ 16 + 1) reached world).2.Sublist
    ((execute babyBearBasis 31 earlier initial world).2 ++
      ((execute babyBearBasis 31 (2 ^ 16 + 1) reached world).2 ++
        (execute babyBearBasis 31 extra (execute babyBearBasis 31 (2 ^ 16 + 1) reached world).1 world).2))
  exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)

open NativeBabyBearPbsExecution (ObservedFieldSuspension) in
/-- One start tick and one coefficient allowance per remaining point
suffice unless a reached point suspends in the actual equality log. -/
theorem completes_or_suspends {count : ℕ} (machine : Machine count BabyBear6) (world : World)
    (inactive : machine.active = none) (positive : 0 < count) (countBound : count * 6 ≤ 36864)
    (fuel : ℕ) (enough : machine.remaining * (2 ^ 16 + 1) ≤ fuel) :
    (execute babyBearBasis 31 fuel machine world).1.remaining = 0 ∨
      world ∈ ObservedFieldSuspension (steps babyBearBasis 31 fuel machine) babyBearModulus := by
  generalize size : machine.remaining = remaining at enough
  induction remaining generalizing machine fuel with
  | zero =>
    left
    rw [NativeLookupEquality.execute_complete babyBearBasis 31 fuel machine world size]
    exact size
  | succ rest ih =>
    have pending : machine.remaining ≠ 0 := by omega
    let started := TypedFieldVector.beginExecute babyBearModulus 6 31 count machine.transcript pointLabel
    let active := { machine with active := some started.1 }
    have start : execute babyBearBasis 31 1 machine world = (active, started.2) := by
      simp only [execute, tickExecute, ite_eq_right pending, inactive, List.append_nil]
      rfl
    cases status : (driveExecute babyBearModulus (2 ^ 16) started.1 world).1 with
    | suspended state =>
      have stopped : (run (TypedFieldRequest.extension babyBearModulus 6 31 (2 ^ 16)
          machine.transcript .vector pointLabel count) world).run.1 = .suspended state := by
        rw [← TypedFieldVector.drive_vector, OracleProgram.run_bind, ObservationReplay.run_bind,
          TypedFieldVector.run_begin, NativeFieldVector.run_drive]
        exact status
      have first := fresh_point_suspension machine world inactive pending countBound state stopped
      have capLe : 2 ^ 16 + 1 ≤ fuel := by
        rw [Nat.succ_mul] at enough
        omega
      obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le capLe
      right
      apply ObservedFieldSuspension.of_sublist first
      simp only [NativeLookupEquality.run_steps]
      rw [NativeLookupEquality.execute_add babyBearBasis 31 (2 ^ 16 + 1) extra]
      exact List.sublist_append_left _ _
    | finished collected returned =>
      have fieldPending : started.1.remaining ≠ 0 := by
        change count * 6 ≠ 0
        omega
      obtain ⟨used, _, usedLe, ran⟩ :=
        active_finished (2 ^ 16) world active started.1 collected returned rfl pending fieldPending status
      let next : Machine count BabyBear6 := ⟨machine.remaining - 1, none,
        machine.draws ++ [⟨TypedFieldVector.value babyBearBasis count collected.values, collected⟩], returned⟩
      have nextSize : next.remaining = rest := by
        change machine.remaining - 1 = rest
        omega
      have point : (execute babyBearBasis 31 (1 + used) machine world).1 = next := by
        rw [NativeLookupEquality.execute_add babyBearBasis 31 1 used, start]
        exact congrArg Prod.fst ran
      have usedFits : 1 + used ≤ fuel := by
        rw [Nat.succ_mul] at enough
        omega
      obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le usedFits
      have extraFits : rest * (2 ^ 16 + 1) ≤ extra := by
        exact Nat.le_of_add_le_add_left (calc
          (1 + used) + rest * (2 ^ 16 + 1) ≤ (1 + 2 ^ 16) + rest * (2 ^ 16 + 1) :=
            Nat.add_le_add_right (Nat.add_le_add_left usedLe 1) _
          _ = (rest + 1) * (2 ^ 16 + 1) := by rw [Nat.succ_mul]; ac_rfl
          _ ≤ (1 + used) + extra := enough)
      have tail := ih next rfl extra nextSize extraFits
      rcases tail with finished | stopped
      · left
        rw [NativeLookupEquality.execute_add babyBearBasis 31 (1 + used) extra]
        dsimp only
        rw [point]
        exact finished
      · right
        apply ObservedFieldSuspension.of_sublist stopped
        simp only [NativeLookupEquality.run_steps]
        rw [NativeLookupEquality.execute_add babyBearBasis 31 (1 + used) extra]
        dsimp only
        rw [point]
        exact List.sublist_append_right _ _

open NativeTranscript (Transcript) in
open NativeRootMessage (Digest) in
open NativeBabyBearPbsExecution (ObservedFieldSuspension) in
/-- Incomplete equality sampling at the per-root tick allowance gives a
suspension witness in the actual equality request. -/
theorem request_cutoff_covered (count fuel : ℕ) (parent : Transcript)
    (roots : List Digest) (fits : roots.length < 2 ^ 64) (world : World)
    (positive : 0 < count) (countBound : count * 6 ≤ 36864)
    (enough : roots.length * (2 ^ 16 + 1) ≤ fuel)
    (cutoff : (run (NativeLookupEquality.request babyBearBasis 31 count fuel parent roots fits) world).run.1.remaining ≠ 0) :
    world ∈ ObservedFieldSuspension
      (NativeLookupEquality.request babyBearBasis 31 count fuel parent roots fits) babyBearModulus := by
  rcases completes_or_suspends (NativeLookupEquality.initial count parent roots fits) world rfl
    positive countBound fuel enough with done | stopped
  · exact (cutoff (by simpa only [NativeLookupEquality.request, NativeLookupEquality.run_steps] using done)).elim
  · exact stopped

open NativeTranscript (Transcript) in
open NativeRootMessage (Digest) in
open NativeBabyBearPbsExecution (ObservedFieldSuspension) in
/-- The seven-point allowance fits the observation-budget cap for the
canonical BabyBear comparison calls. -/
theorem canonical_request_cutoff (count : ℕ) (parent : Transcript) (roots : List Digest)
    (fits : roots.length < 2 ^ 64) (world : World) (dimension : 0 < count ∧ count ≤ 63)
    (points : roots.length ≤ 7)
    (cutoff : (run (NativeLookupEquality.request babyBearBasis 31 count (7 * (2 ^ 16 + 1))
      parent roots fits) world).run.1.remaining ≠ 0) :
    world ∈ ObservedFieldSuspension
      (NativeLookupEquality.request babyBearBasis 31 count (7 * (2 ^ 16 + 1)) parent roots fits) babyBearModulus :=
  request_cutoff_covered count _ parent roots fits world dimension.1 (by omega)
    (Nat.mul_le_mul_right _ points) cutoff

open NativeTranscript (Transcript) in
open NativeRootMessage (Digest) in
open NativeUsizeMessage (Usize) in
open NativeBabyBearLookupPrelude (Request prepare schedule) in
open NativeBabyBearPbsExecution (ObservedFieldSuspension) in
/-- The reached equality cutoff is observable in the actual capped lookup
prelude, following the completed lookup batch and its helper-root binding. -/
theorem prelude_equality_cutoff_covered (n : Usize) (requests : NativePrefixCodec.Vector Request)
    (roots : NativePrefixCodec.Vector Digest) (lookupFuel equalityFuel : ℕ)
    (parent next : Transcript) (world : World)
    (entries : roots.val.length = (requests.val.map Request.repetitions).sum)
    (multiplicities : requests.val.all
      (fun request => decide (request.table.length = request.multiplicities.val.length)) = true)
    (dimension : 0 < n.val ∧ n.val ≤ 63)
    (enough : roots.val.length * (2 ^ 16 + 1) ≤ equalityFuel)
    (reached : (run (NativeLookupBatch.steps babyBearBasis 31 lookupFuel
      (NativeLookupBatch.initial (schedule requests) parent)) world).run.1.control = .finished next)
    (cutoff : (run (NativeLookupEquality.request babyBearBasis 31 n.val equalityFuel
      next roots.val roots.property) world).run.1.remaining ≠ 0) :
    world ∈ ObservedFieldSuspension (prepare n requests roots lookupFuel equalityFuel parent) babyBearModulus := by
  have stopped := request_cutoff_covered n.val equalityFuel next roots.val roots.property world
    dimension.1 (by omega) enough cutoff
  apply ObservedFieldSuspension.of_sublist stopped
  unfold prepare
  simp only [entries, decide_true, multiplicities, Bool.and_self, ite_true, OracleProgram.run_bind,
    ObservationReplay.run_bind, reached]
  exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)

end FormalProof4FHE.HasteBoots.NativeLookupEqualityFuel
