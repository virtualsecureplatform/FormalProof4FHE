module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsForged
public import FormalProof4FHE.HasteBoots.UnboundedHistorySecurity
@[expose] public section

/-! Chronological submission and work histories of the calibrated self-verifying
private-coin machine. A submission decoder may select a request at every fuel
using the machine state and observations so far. The verifier checks the
request against those observations. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsMachineHistory
open ConstructedGoldPbsExperiment (Reference Accepted claimedOutput publicFields)
open ConstructedGoldClassicalStandardEntry (Context program)
open ConstructedGoldPbsIncrementSplit (nttRoot)
open ClassicalGoldRoleBundle (Bundle parameters)
open NativeTranscript (Observation)
open NativeFields (goldilocksModulus)
open InterpreterScalarLifetime (privateProgram)
open PrivateCoinReplay (Tape)
open PrivateCoinByteMachine (Instruction State initialise tickCost)
open InputIndexedOracle (Input World law)
open SecurityExperiment (History Event)
open MeasureTheory
noncomputable section

abbrev Output := NativePublic.Ciphertext goldilocksModulus 728
abbrev Outcome := Option (Event Reference Output)
local instance : MeasurableSpace Outcome := ⊤

structure Request (M : Type) where
  ctx : Context M
  memory : M
  reference : Reference

structure Adversary (M : Type) where
  coins : Measure Tape
  code : List Instruction
  publicData : Input
  privateData : ClosedByteMachine.Tape → Input
  submission : ℕ → State × List Observation → Option (Request M)

/-- All verification and commitment evidence for a submitted request must
be available at the time of submission. -/
def CheckedAt {M : Type} (bundle : Bundle) (req : Request M) (log : List Observation) (world : World) : Prop :=
  let ctx := req.ctx
  let psi := nttRoot ctx.runtime.tables
  ctx.bundle = bundle ∧ ctx.repetitions.val ≤ 2^14 ∧ ctx.switchingRepetitions.val ≤ 2^14 ∧
    IsPrimitiveRoot psi (2^(10+1)) ∧ Accepted ctx req.memory world ∧
    (OracleProgram.run (program ctx req.memory) world).run.2.Sublist log ∧
    ConstructedGoldPbsSetup.SetupDecoding (parameters ctx.bundle .finalCoefficients) psi world log (publicFields ctx) req.reference ∧
    ConstructedGoldPbsBlindSetup.blindCommitted (parameters ctx.bundle .coefficients) psi world log ctx.binary.roots.val req.reference.key

def Checked {M : Type} (bundle : Bundle) (req : Request M) (log : List Observation) : Prop :=
  ∃ world, CheckedAt bundle req log world

/-- On an actual machine log the log-only decision agrees with verification
in the actual oracle world, for correct and incorrect submissions alike. -/
theorem checked_iff {M : Type} (bundle : Bundle) (req : Request M) (log : List Observation)
    (actual : World) (truthful : ObservationReplay.Agrees actual log) :
    Checked bundle req log ↔ CheckedAt bundle req log actual := by
  constructor
  · rintro ⟨world,calibrated,small,switching,primitive,⟨prior,reached,w,p,verified⟩,observed,decoded,committed⟩
    have same := (OracleProgram.run_replay (program req.ctx req.memory)).replay world actual
      (fun obs h => truthful obs (observed.subset h))
    exact ⟨calibrated,small,switching,primitive,⟨prior,reached,w,p,by rw [same]; exact verified⟩,
      by rw [same]; exact observed,
      ConstructedGoldPbsSetup.setupDecoding_replay _ _ world actual _ truthful _ _ decoded,
      ConstructedGoldPbsForged.blindCommitted_replay _ _ world actual _ truthful _ _ committed⟩
  · exact fun h => ⟨actual,h⟩

def submissionEvent {M : Type} (bundle : Bundle) (a : Adversary M) (fuel : ℕ)
    (result : State × List Observation) : Outcome := by
  classical
  exact (a.submission fuel result).map fun req =>
    .submission req.reference (claimedOutput req.ctx.statement) (decide (Checked bundle req result.2))

def work (n : ℕ) : Outcome := some (.work .attacker ⟨⟨0,0,0⟩,0,0,n⟩)

def result {M : Type} (a : Adversary M) (fuel : ℕ) (e : Tape × World) :=
  (OracleProgram.run (privateProgram a.code a.publicData e.1 a.privateData fuel) e.2).run

def history {M : Type} (bundle : Bundle) (a : Adversary M) (e : Tape × World) : History Reference Output
  | 0 => work (initialise a.code a.privateData).work
  | k+1 => if k % 2 = 0 then submissionEvent bundle a (k/2) (result a (k/2) e)
    else work (tickCost a.code a.publicData (result a (k/2) e).1)

theorem history_measurable {M : Type} (bundle : Bundle) (a : Adversary M) :
    Measurable (history bundle a) := by
  apply Measurable.of_eval
  intro k
  cases k with
  | zero => exact measurable_const
  | succ k =>
    intro s _
    by_cases h : k % 2 = 0
    · simpa only [history,ite_eq_left h,Set.preimage,result,privateProgram] using PrivateCoinScores.event_measurable
        (fun tape => OracleProgram.run_replay (PrivateCoinByteMachine.take a.code a.publicData tape (k/2) (initialise a.code a.privateData)))
        (PrivateCoinByteMachine.take_finiteResult a.code a.publicData (k/2) (initialise a.code a.privateData))
        (fun r => submissionEvent bundle a (k/2) r ∈ s)
    · simpa only [history,ite_eq_right h,Set.preimage,result,privateProgram] using PrivateCoinScores.event_measurable
        (fun tape => OracleProgram.run_replay (PrivateCoinByteMachine.take a.code a.publicData tape (k/2) (initialise a.code a.privateData)))
        (PrivateCoinByteMachine.take_finiteResult a.code a.publicData (k/2) (initialise a.code a.privateData))
        (fun r => work (tickCost a.code a.publicData r.1) ∈ s)

def experiment {M : Type} (bundle : Bundle) (a : Adversary M) : Measure (History Reference Output) :=
  (a.coins.prod law).map (history bundle a)

def Correct (ref : Reference) (output : Output) : Prop := output = ref.output

theorem bad_covered {M : Type} (bundle : Bundle) (a : Adversary M) (e : Tape × World)
    (bad : SecurityExperiment.HistoryBad Correct (history bundle a e)) :
    ConstructedGoldPbsForged.ForgedWithin (some (2^14)) M bundle a.code a.publicData a.privateData e := by
  classical
  obtain ⟨time,ref,output,sub,wrong⟩ := bad
  cases time with
  | zero => cases sub
  | succ k =>
    simp only [history] at sub
    split at sub
    · let fuel := k/2
      let r := result a fuel e
      change submissionEvent bundle a fuel r = _ at sub
      cases sel : a.submission fuel r with
      | none => simp [submissionEvent,sel] at sub
      | some req =>
        simp only [submissionEvent,sel,Option.map_some,Option.some.injEq,Event.submission.injEq,
          decide_eq_true_eq] at sub
        obtain ⟨rfl,rfl,ok⟩ := sub
        have truthful := (OracleProgram.run_replay (privateProgram a.code a.publicData e.1 a.privateData fuel)).truthful e.2
        obtain ⟨calibrated,small,switching,primitive,accepted,observed,decoded,committed⟩ :=
          (checked_iff bundle req _ e.2 truthful).mp ok
        exact ⟨fuel,⟨req.ctx,calibrated,req.memory,accepted,observed⟩,req.reference,
          ⟨⟨primitive,decoded,wrong⟩,switching,committed⟩,small⟩
    · cases sub

theorem prefix_steps {M : Type} (bundle : Bundle) (a : Adversary M) (e : Tape × World) (fuel : ℕ) :
    SecurityExperiment.prefixSteps .attacker (history bundle a e) (2*fuel+1) = (result a fuel e).1.work := by
  induction fuel with
  | zero => simp [SecurityExperiment.prefixSteps,history,work,SecurityExperiment.eventSteps]; rfl
  | succ fuel ih =>
    rw [show 2*(fuel+1)+1 = (2*fuel+1)+1+1 by omega]
    unfold SecurityExperiment.prefixSteps at ih ⊢
    rw [Finset.sum_range_succ,Finset.sum_range_succ,ih]
    have hs : ((history bundle a e (2*fuel+1)).elim 0 (SecurityExperiment.eventSteps .attacker)) = 0 := by
      classical
      simp only [history,Nat.mul_mod_right,ite_true]
      unfold submissionEvent
      cases a.submission (2*fuel/2) (result a (2*fuel/2) e) <;> rfl
    have ht : ((history bundle a e (2*fuel+1+1)).elim 0 (SecurityExperiment.eventSteps .attacker)) =
        tickCost a.code a.publicData (result a fuel e).1 := by
      rw [history,ite_eq_right (by omega),show (2*fuel+1)/2 = fuel by omega]
      rfl
    rw [hs,ht,Nat.add_zero]
    exact (PrivateCoinByteWork.take_succ_work a.code a.publicData e.1 fuel (initialise a.code a.privateData) e.2).symm

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsMachineHistory
