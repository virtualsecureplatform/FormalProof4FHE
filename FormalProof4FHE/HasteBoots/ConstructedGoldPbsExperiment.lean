module
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalStandardEntry
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchMeaning
public import FormalProof4FHE.HasteBoots.CanonicalPBS
public import FormalProof4FHE.HasteBoots.InterpreterScalarLifetime
public import FormalProof4FHE.HasteBoots.PrivateCoinScores
@[expose] public section

/-! Wrong-output experiment for the calibrated native Goldilocks PBS verifier.
An accepted standard-entry run is observed inside an ambient program; the
claimed output, inputs and final accumulator are read from the raw statement
and proof words. The public key roots and context digests are NOT bound to an
application key here: the event is stated relative to an explicit `Decoding`
relation between the verifier's public fields and a reference key, input and
LUT stride, to be discharged by a later setup-binding step. Only definitions,
replay invariance and measurability are claimed; no probability bound. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExperiment
open ClassicalGoldRoleBundle (Bundle)
open ConstructedGoldClassicalStandardEntry (Context program)
open ConstructedGoldClassicalKeySwitchEntry (Prefix)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work)
open NativeGoldRelationOpenings (Progress)
open NativeGoldPbsSetupWire (BinaryKey Statement)
open NativeGoldKeySwitchMeaning (address)
open NativeFieldRepresentation (GoldWord goldValue)
open NativeFields (goldilocksModulus)
open NativeBlindRotation (Cipher)
open NativeUsizeMessage (Usize)
open NativeRootMessage (Digest)
open NativePrefixCodec (Vector)
open NativeTranscript (Observation)
open InputIndexedOracle (Input World)
open OracleProgram (Program run)
open PrivateCoinReplay (Tape)
open PrivateCoinByteMachine (Instruction initialise take)
open InterpreterScalarLifetime (privateProgram)
open MeasureTheory
noncomputable section

/-- The calibrated verifier reaches the end of the final key-switch extraction. -/
def Accepted {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World) : Prop :=
  ∃ (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory),
    (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress)))

/-- An accepted calibrated verifier run whose observations occur, in order,
in the ambient program's history. No analysis fact is stored. -/
structure Run (Memory : Type) (bundle : Bundle) {A : Type} (ambient : Program A) (world : World) where
  ctx : Context Memory
  calibrated : ctx.bundle = bundle
  memory : Memory
  accepted : Accepted ctx memory world
  observed : (run (program ctx memory) world).run.2.Sublist (run ambient world).run.2

/-- Verifier fields that are public inputs of a PBS call. Proofs, schedulers
and fuels are excluded. -/
structure Public where
  id : Digest
  lutStep : Usize
  repetitions : Usize
  binary : BinaryKey
  switchingContext : Digest
  switchingRoots : Vector Digest
  switchingRepetitions : Usize
  statement : Statement

def publicFields {Memory : Type} (ctx : Context Memory) : Public :=
  ⟨ctx.id,ctx.lutStep,ctx.repetitions,ctx.binary,ctx.switchingContext,ctx.switchingRoots,ctx.switchingRepetitions,ctx.statement⟩

/-- Total raw-word ciphertext reader; positions past the list read zero. -/
def ciphertext (mask : List GoldWord) (body : GoldWord) : NativePublic.Ciphertext goldilocksModulus 728 :=
  ⟨fun index => goldValue (mask.getD index.val 0),goldValue body⟩

/-- The requested output of the statement, as retained by the final stage. -/
def claimedOutput (statement : Statement) : NativePublic.Ciphertext goldilocksModulus 728 :=
  ciphertext statement.outputA.val statement.outputB

/-- The two input ciphertexts of the statement. -/
def claimedInput (statement : Statement) : NativePBS.Inputs goldilocksModulus 728 :=
  (ciphertext statement.leftA.val statement.leftB,ciphertext statement.rightA.val statement.rightB)

/-- The final blind-rotation accumulator carried by the proof sources, in the
flat mask/body layout of `NativeGoldKeySwitchMeaning.cipher`. -/
def claimedAccumulator {Memory : Type} (ctx : Context Memory) : Cipher goldilocksModulus 1024 :=
  fun half index => goldValue (ctx.proof.payload.sources.finalAccumulator.val.getD (address 1024 half index) 0)

/-- Application-level reference data for one Goldilocks PBS call. -/
structure Reference where
  stride : ℕ
  key : NativePBS.PublicKey goldilocksModulus 1024 728 8 13
  input : NativePBS.Inputs goldilocksModulus 728

/-- Blind-rotation result of the corrected public reference. -/
def Reference.accumulator (reference : Reference) : Cipher goldilocksModulus 1024 :=
  NativeBlindRotation.run 8
    (NativePBS.controls reference.key (NativePublic.frontend (n := 1024) reference.stride reference.input.1 reference.input.2))
    (NativePBS.initial (NativePublic.frontend (n := 1024) reference.stride reference.input.1 reference.input.2))

/-- Output of the corrected public reference evaluator. -/
def Reference.output (reference : Reference) : NativePublic.Ciphertext goldilocksModulus 728 :=
  CanonicalPBS.evaluate 8 5 reference.stride (by decide) reference.key reference.input

/-- Stand-in for the not yet formalised setup binding: which reference key,
inputs and stride the verifier's public fields denote. -/
abbrev Decoding := Public → Reference → Prop

/-- The statement part of the intended decoding; the key part is left open. -/
def statementDecoding (key : Public → NativePBS.PublicKey goldilocksModulus 1024 728 8 13 → Prop) : Decoding :=
  fun fields reference => reference.stride = fields.lutStep.val ∧ reference.input = claimedInput fields.statement ∧
    key fields reference.key

/-- An accepted calibrated run, observed in `log`, whose claimed output is not
the reference output of some decoding of its public fields. -/
def Wrong (Memory : Type) (bundle : Bundle) (decoding : Decoding) (world : World) (log : List Observation) : Prop :=
  ∃ (ctx : Context Memory) (memory : Memory), ctx.bundle = bundle ∧ Accepted ctx memory world ∧
    (run (program ctx memory) world).run.2.Sublist log ∧
    ∃ reference, decoding (publicFields ctx) reference ∧ claimedOutput ctx.statement ≠ reference.output

theorem wrong_iff_run (Memory : Type) (bundle : Bundle) (decoding : Decoding) {A : Type} (ambient : Program A) (world : World) :
    Wrong Memory bundle decoding world (run ambient world).run.2 ↔
      ∃ witness : Run Memory bundle ambient world, ∃ reference, decoding (publicFields witness.ctx) reference ∧
        claimedOutput witness.ctx.statement ≠ reference.output := by
  constructor
  · rintro ⟨ctx,memory,calibrated,accepted,observed,wrong⟩
    exact ⟨⟨ctx,calibrated,memory,accepted,observed⟩,wrong⟩
  · rintro ⟨witness,wrong⟩
    exact ⟨witness.ctx,witness.memory,witness.calibrated,witness.accepted,witness.observed,wrong⟩

/-- Self-verifying private-coin event: at some runtime horizon the attacker
machine's own history contains an accepted calibrated run with a wrong output. -/
def WrongOutput (Memory : Type) (bundle : Bundle) (decoding : Decoding) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (execution : Tape × World) : Prop :=
  ∃ fuel, ∃ witness : Run Memory bundle (privateProgram code publicData execution.1 privateData fuel) execution.2,
    ∃ reference, decoding (publicFields witness.ctx) reference ∧ claimedOutput witness.ctx.statement ≠ reference.output

/-- Acceptance and its observations are fixed by any world agreeing with a
log that contains them. -/
theorem wrong_replay (Memory : Type) (bundle : Bundle) (decoding : Decoding) (world other : World) (log : List Observation)
    (agrees : ObservationReplay.Agrees other log) (wrong : Wrong Memory bundle decoding world log) :
    Wrong Memory bundle decoding other log := by
  obtain ⟨ctx,memory,calibrated,⟨prior,reached,work,progress,computed⟩,observed,output⟩ := wrong
  have same := (OracleProgram.run_replay (program ctx memory)).replay world other
    (fun entry member => agrees entry (observed.subset member))
  exact ⟨ctx,memory,calibrated,⟨prior,reached,work,progress,by rw [same]; exact computed⟩,by rw [same]; exact observed,output⟩

def HistoryWrong (Memory : Type) (bundle : Bundle) (decoding : Decoding) (log : List Observation) : Prop :=
  ∃ world, Wrong Memory bundle decoding world log

theorem wrong_iff_history (Memory : Type) (bundle : Bundle) (decoding : Decoding) (world : World) (log : List Observation)
    (truthful : ObservationReplay.Agrees world log) :
    Wrong Memory bundle decoding world log ↔ HistoryWrong Memory bundle decoding log :=
  ⟨fun wrong => ⟨world,wrong⟩,fun ⟨other,wrong⟩ => wrong_replay Memory bundle decoding other world log truthful wrong⟩

/-- The event is measurable for every memory type and every decoding relation. -/
theorem wrongOutput_measurable (Memory : Type) (bundle : Bundle) (decoding : Decoding) (code : List Instruction)
    (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) :
    MeasurableSet {execution | WrongOutput Memory bundle decoding code publicData privateData execution} := by
  have equal : {execution | WrongOutput Memory bundle decoding code publicData privateData execution} =
      ⋃ fuel : ℕ, {execution : Tape × World | HistoryWrong Memory bundle decoding
        (run (take code publicData execution.1 fuel (initialise code privateData)) execution.2).run.2} := by
    ext execution
    simp only [WrongOutput,Set.mem_ofPred_eq,Set.mem_iUnion]
    refine exists_congr (fun fuel => ?_)
    rw [← wrong_iff_history Memory bundle decoding execution.2 _ ((OracleProgram.run_replay _).truthful execution.2)]
    exact (wrong_iff_run Memory bundle decoding (privateProgram code publicData execution.1 privateData fuel) execution.2).symm
  rw [equal]
  exact MeasurableSet.iUnion (fun fuel => PrivateCoinScores.event_measurable
    (fun tape => OracleProgram.run_replay (take code publicData tape fuel (initialise code privateData)))
    (PrivateCoinByteMachine.take_finiteResult code publicData fuel (initialise code privateData))
    (fun result => HistoryWrong Memory bundle decoding result.2))

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExperiment
