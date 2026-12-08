module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindKeyWork
@[expose] public section

/-! Witness-local wrong-output event of the calibrated native Goldilocks PBS
verifier.

`Setup` collects, for one accepted run and one reference, the three
conditions that earlier headlines imposed in part on every accepted run of
the execution: `Decoded` (primitive table root, honest switching-key roots,
statement inputs, wrong claimed output), `switchingRepetitions ≤ 2^14`, and
`blindCommitted` (honest bootstrapping-key roots for the same reference key,
world and history). `Forged` holds when, at some horizon, the machine history
contains an accepted calibrated run with a reference satisfying `Setup`.
Other accepted runs of the same execution are not constrained.

Claimed: measurability of `Forged`; the inclusion
`Budgeted ∧ BlindHonest ∧ WrongOutput → Forged` (`forged_of_global`) and
`Forged → WrongOutput`; replay invariance and monotonicity of the setup
conditions; and `setup_exists`, satisfiability of the two commitment
conditions on one truthful history.

Not claimed: any probability bound (see `ConstructedGoldPbsForgedWork`); that
an accepted run carries the roots of `setup_exists`; that the history is
produced by a setup program. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsForged
open ConstructedGoldPbsLookupWork (Budgeted)
open ConstructedGoldPbsBlindKeyWork (BlindHonest)
open ConstructedGoldPbsBlindSetup (blindCommitted BlindCommitment blindCommitment_mono)
open ConstructedGoldPbsSetup (SetupDecoding setupDecoding_replay keyCommitment_mono)
open ConstructedGoldPbsIncrementSplit (nttRoot)
open ConstructedGoldPbsExperiment (Run Accepted Reference Public claimedInput)
open ConstructedGoldPbsSetupResidual (Decoded WrongOutput)
open ClassicalGoldRoleBundle (Bundle parameters)
open ConstructedGoldClassicalStandardEntry (Context program)
open NativeFields (Goldilocks goldilocksModulus)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open NativeBrakedownContext (Parameters)
open NativeGoldBlockCode (Stored)
open NativePrefixCodec (Vector)
open InputIndexedOracle (Input World)
open OracleProgram (run)
open PrivateCoinReplay (Tape)
open PrivateCoinByteMachine (Instruction initialise take)
open InterpreterScalarLifetime (privateProgram)
open MeasureTheory
noncomputable section

/-- Conditions on one run and one reference: `Decoded`, the repetition
budget, and honestly committed bootstrapping-key roots for the reference key. -/
def Setup {Memory : Type} (ctx : Context Memory) (world : World) (log : List Observation) (reference : Reference) : Prop :=
  Decoded ctx world log reference ∧ ctx.switchingRepetitions.val ≤ 2^14 ∧
    blindCommitted (parameters ctx.bundle .coefficients) (nttRoot ctx.runtime.tables) world log ctx.binary.roots.val reference.key

/-- Self-verifying private-coin event: at some horizon the machine history
contains an accepted calibrated run and a reference with `Setup` for that run. -/
def Forged (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (execution : Tape × World) : Prop :=
  ∃ fuel, ∃ witness : Run Memory bundle (privateProgram code publicData execution.1 privateData fuel) execution.2,
    ∃ reference, Setup witness.ctx execution.2
      (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2 reference

/-- A repetition limit on the same accepted run as the decoded statement.
The unrestricted case reduces to the original setup. -/
def SetupWithin {M : Type} (limit : Option ℕ) (ctx : Context M) (world : World)
    (log : List Observation) (reference : Reference) : Prop :=
  match limit with
  | none => Setup ctx world log reference
  | some n => Setup ctx world log reference ∧ ctx.repetitions.val ≤ n

theorem SetupWithin.setup {M : Type} {limit : Option ℕ} {ctx : Context M} {world : World}
    {log : List Observation} {ref : Reference} (h : SetupWithin limit ctx world log ref) :
    Setup ctx world log ref := by
  cases limit with
  | none => exact h
  | some _ => exact h.1

def ForgedWithin (limit : Option ℕ) (M : Type) (bundle : Bundle) (code : List Instruction)
    (pub : Input) (priv : ClosedByteMachine.Tape → Input) (e : Tape × World) : Prop :=
  ∃ fuel, ∃ w : Run M bundle (privateProgram code pub e.1 priv fuel) e.2,
    ∃ ref, SetupWithin limit w.ctx e.2 (run (privateProgram code pub e.1 priv fuel) e.2).run.2 ref

/-- The event is contained in the wrong-output event. -/
theorem forged_wrong (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (execution : Tape × World)
    (failed : Forged Memory bundle code publicData privateData execution) :
    WrongOutput Memory bundle code publicData privateData execution := by
  obtain ⟨fuel,witness,reference,decoded,_⟩ := failed
  exact ⟨fuel,witness,reference,decoded⟩

/-- The event of the earlier headline is contained in `Forged`. -/
theorem forged_of_global (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (execution : Tape × World)
    (budget : Budgeted Memory bundle code publicData privateData execution)
    (honest : BlindHonest Memory bundle code publicData privateData execution)
    (failed : WrongOutput Memory bundle code publicData privateData execution) :
    Forged Memory bundle code publicData privateData execution := by
  obtain ⟨fuel,witness,reference,decoded⟩ := failed
  exact ⟨fuel,witness,reference,decoded,budget fuel witness,honest fuel witness reference decoded⟩

/-- The bootstrapping-key commitments are fixed by any world agreeing with the history. -/
theorem blindCommitted_replay (parameters : Parameters Stored) (psi : Goldilocks) (world other : World)
    (history : List Observation) (agrees : ObservationReplay.Agrees other history) (roots : List Digest)
    (key : NativePBS.PublicKey goldilocksModulus 1024 728 8 13)
    (committed : blindCommitted parameters psi world history roots key) :
    blindCommitted parameters psi other history roots key := by
  intro half level
  obtain ⟨root,found,table,payload,reads,encoded,same,hashed⟩ := committed half level
  have moved := ConstructedGoldPbsSetup.hashed_replay world other history agrees payload hashed
  exact ⟨root,found,table,payload,reads,encoded,same.trans moved.1.symm,moved.2⟩

/-- The bootstrapping-key commitments persist in a longer history. -/
theorem blindCommitted_mono (parameters : Parameters Stored) (psi : Goldilocks) (world : World)
    (history later : List Observation) (included : history ⊆ later) (roots : List Digest)
    (key : NativePBS.PublicKey goldilocksModulus 1024 728 8 13)
    (committed : blindCommitted parameters psi world history roots key) :
    blindCommitted parameters psi world later roots key := by
  intro half level
  obtain ⟨root,found,commitment⟩ := committed half level
  exact ⟨root,found,blindCommitment_mono parameters psi world history later included _ root commitment⟩

/-- The setup decoding persists in a longer history. -/
theorem setupDecoding_mono (parameters : Parameters Stored) (psi : Goldilocks) (world : World)
    (history later : List Observation) (included : history ⊆ later) (fields : Public) (reference : Reference)
    (decoded : SetupDecoding parameters psi world history fields reference) :
    SetupDecoding parameters psi world later fields reference := by
  obtain ⟨stride,input,key⟩ := decoded
  refine ⟨stride,input,fun level => ?_⟩
  obtain ⟨root,found,committed⟩ := key level
  exact ⟨root,found,keyCommitment_mono parameters psi world history later included _ root committed⟩

/-- An accepted calibrated run, observed in `log`, with `Setup` in `log` for some reference. -/
def Wrong (Memory : Type) (bundle : Bundle) (world : World) (log : List Observation) : Prop :=
  ∃ (ctx : Context Memory) (memory : Memory), ctx.bundle = bundle ∧ Accepted ctx memory world ∧
    (run (program ctx memory) world).run.2.Sublist log ∧ ∃ reference, Setup ctx world log reference

theorem wrong_iff_run (Memory : Type) (bundle : Bundle) {A : Type} (ambient : OracleProgram.Program A) (world : World) :
    Wrong Memory bundle world (run ambient world).run.2 ↔
      ∃ witness : Run Memory bundle ambient world, ∃ reference, Setup witness.ctx world (run ambient world).run.2 reference := by
  constructor
  · rintro ⟨ctx,memory,calibrated,accepted,observed,wrong⟩
    exact ⟨⟨ctx,calibrated,memory,accepted,observed⟩,wrong⟩
  · rintro ⟨witness,wrong⟩
    exact ⟨witness.ctx,witness.memory,witness.calibrated,witness.accepted,witness.observed,wrong⟩

/-- Acceptance, its observations and the setup conditions are fixed by any
world agreeing with a log that contains them. -/
theorem wrong_replay (Memory : Type) (bundle : Bundle) (world other : World) (log : List Observation)
    (agrees : ObservationReplay.Agrees other log) (wrong : Wrong Memory bundle world log) : Wrong Memory bundle other log := by
  obtain ⟨ctx,memory,calibrated,⟨prior,reached,work,progress,computed⟩,observed,reference,
    ⟨primitive,decoded,output⟩,small,committed⟩ := wrong
  have same := (OracleProgram.run_replay (program ctx memory)).replay world other
    (fun entry member => agrees entry (observed.subset member))
  exact ⟨ctx,memory,calibrated,⟨prior,reached,work,progress,by rw [same]; exact computed⟩,by rw [same]; exact observed,
    reference,⟨primitive,setupDecoding_replay _ _ world other log agrees _ reference decoded,output⟩,small,
    blindCommitted_replay _ _ world other log agrees _ _ committed⟩

def HistoryWrong (Memory : Type) (bundle : Bundle) (log : List Observation) : Prop :=
  ∃ world, Wrong Memory bundle world log

theorem wrong_iff_history (Memory : Type) (bundle : Bundle) (world : World) (log : List Observation)
    (truthful : ObservationReplay.Agrees world log) : Wrong Memory bundle world log ↔ HistoryWrong Memory bundle log :=
  ⟨fun wrong => ⟨world,wrong⟩,fun ⟨other,wrong⟩ => wrong_replay Memory bundle other world log truthful wrong⟩

/-- The event is measurable for every memory type. -/
theorem forged_measurable (Memory : Type) (bundle : Bundle) (code : List Instruction)
    (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) :
    MeasurableSet {execution | Forged Memory bundle code publicData privateData execution} := by
  have equal : {execution | Forged Memory bundle code publicData privateData execution} =
      ⋃ fuel : ℕ, {execution : Tape × World | HistoryWrong Memory bundle
        (run (take code publicData execution.1 fuel (initialise code privateData)) execution.2).run.2} := by
    ext execution
    simp only [Forged,Set.mem_ofPred_eq,Set.mem_iUnion]
    refine exists_congr (fun fuel => ?_)
    rw [← wrong_iff_history Memory bundle execution.2 _ ((OracleProgram.run_replay _).truthful execution.2)]
    exact (wrong_iff_run Memory bundle (privateProgram code publicData execution.1 privateData fuel) execution.2).symm
  rw [equal]
  exact MeasurableSet.iUnion (fun fuel => PrivateCoinScores.event_measurable
    (fun tape => OracleProgram.run_replay (take code publicData tape fuel (initialise code privateData)))
    (PrivateCoinByteMachine.take_finiteResult code publicData fuel (initialise code privateData))
    (fun result => HistoryWrong Memory bundle result.2))

/-- The two commitment conditions of `Setup` are jointly satisfiable: for
every bundle, root `psi`, world and reference key there are thirteen
switching-key roots, sixteen bootstrapping-key roots and one truthful history
such that all public fields carrying the switching roots decode to the
reference with that key, and the bootstrapping roots are committed to it. -/
theorem setup_exists (bundle : Bundle) (psi : Goldilocks) (world : World)
    (key : NativePBS.PublicKey goldilocksModulus 1024 728 8 13) :
    ∃ (switching : Vector Digest) (blind : List Digest) (history : List Observation),
      switching.val.length = 13 ∧ blind.length = 16 ∧ ObservationReplay.Agrees world history ∧
      (∀ fields : Public, fields.switchingRoots = switching →
        SetupDecoding (parameters bundle .finalCoefficients) psi world history fields
          ⟨fields.lutStep.val,key,claimedInput fields.statement⟩) ∧
      blindCommitted (parameters bundle .coefficients) psi world history blind key := by
  obtain ⟨switching,first,count,truthful,decoded⟩ := ConstructedGoldPbsSetupExists.setupDecoding_exists bundle psi world key
  obtain ⟨blind,second,size,agrees,committed⟩ := ConstructedGoldPbsBlindSetup.blindCommitted_exists bundle psi world key
  exact ⟨switching,blind,first ++ second,count,size,(ObservationReplay.agrees_append world first second).mpr ⟨truthful,agrees⟩,
    fun fields same => setupDecoding_mono _ psi world first _ (List.subset_append_left first second) fields _ (decoded fields same),
    blindCommitted_mono _ psi world second _ (List.subset_append_right first second) blind key committed⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsForged
