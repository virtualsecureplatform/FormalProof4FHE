module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsKeyBinding
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsIncrementResidual
@[expose] public section

/-! Wrong-output bound of the calibrated native Goldilocks PBS verifier under
the honest-setup decoding of `ConstructedGoldPbsSetup`.

`WrongOutput` holds when, at some horizon, the machine history contains an
accepted standard-entry run such that (a) the NTT root its table backend
loads for size 1024 is a primitive `2^11`-th root, (b) its switching-key
roots are the honest commitments, in the same world and with all hash
observations in the same machine history, of the transformed rows of a
reference key, (c) the reference stride and inputs are those of the
statement, and (d) the claimed output differs from the reference output.
(a) is an explicit hypothesis on the run: the table backend is abstract and
the verifier does not check the root it loads.

Claimed: measurability of the event; the pointwise case split `cases`, which
keeps horizon, run and reference; and the two bounds with the rates of
`ConstructedGoldPbsIncrementResidual` and a smaller residual. The decoding
depends on the world and the history, so the earlier theorems, stated for a
fixed `Decoding`, are not instantiated; their deterministic splits and
charged-event bounds are reused. Relative to the earlier residual, the
table-root case is excluded by (a), `WrongKeyRows` is the hash event by
`ConstructedGoldPbsKeyBinding.wrongKeyRows_bad`, and every hash event is the
already charged `PrivateCoinSharedHash.Root`.

Not claimed: any bound for `Residual` (wrong claimed accumulator, unframed
factor opening, `WrongDigits`, `WrongProduct`, `WrongTransform`); binding of
the bootstrapping-key roots, on which the wrong-accumulator case depends. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsSetupResidual
open ConstructedGoldPbsExperiment (Run Accepted Reference publicFields claimedOutput)
open ConstructedGoldPbsSetup (SetupDecoding setupDecoding_replay)
open ConstructedGoldPbsStageSplit (BlindResidual)
open ConstructedGoldPbsAmbientSplit (View candidate)
open ConstructedGoldPbsIncrementSplit (Unframed nttRoot Factors WrongDigits WrongProduct WrongTransform)
open ConstructedGoldPbsOpeningWork (OpeningCase)
open ConstructedGoldPbsAlgebraicWork (AlgebraicCase)
open ConstructedGoldPbsHidingWork (HidingCase)
open ConstructedGoldPbsTailWork (TailCase)
open ConstructedGoldClassicalExtractionSourceOutput (radius)
open NativeGoldKeySwitchTableDecoder (decodeTables)
open ClassicalGoldRoleBundle (Bundle)
open ConstructedGoldClassicalStandardEntry (Context program original)
open ConstructedGoldClassicalKeySwitchEntry (Prefix)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work)
open NativeGoldRelationOpenings (Progress)
open NativeGoldPcsWorkers (Prepared)
open NativeFields (Goldilocks)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open InputIndexedOracle (Input World law)
open OracleProgram (run)
open PrivateCoinReplay (Tape)
open PrivateCoinByteMachine (Instruction initialise take)
open InterpreterScalarLifetime (privateProgram)
open MeasureTheory
noncomputable section

/-- The run's table root is primitive, its public fields decode to
`reference` under the honest setup in `world` and `log`, and its claimed
output is not the reference output. -/
def Decoded {Memory : Type} (ctx : Context Memory) (world : World) (log : List Observation) (reference : Reference) : Prop :=
  IsPrimitiveRoot (nttRoot ctx.runtime.tables) (2^(10+1)) ∧
    SetupDecoding (ClassicalGoldRoleBundle.parameters ctx.bundle .finalCoefficients) (nttRoot ctx.runtime.tables) world log
      (publicFields ctx) reference ∧
    claimedOutput ctx.statement ≠ reference.output

/-- An accepted calibrated run, observed in `log`, with a wrong output under the honest setup in `log`. -/
def Wrong (Memory : Type) (bundle : Bundle) (world : World) (log : List Observation) : Prop :=
  ∃ (ctx : Context Memory) (memory : Memory), ctx.bundle = bundle ∧ Accepted ctx memory world ∧
    (run (program ctx memory) world).run.2.Sublist log ∧ ∃ reference, Decoded ctx world log reference

/-- Self-verifying private-coin event: at some horizon the machine history
contains an accepted calibrated run and the honest commitment of a reference
key under that run's switching-key roots, and the claimed output is wrong. -/
def WrongOutput (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (execution : Tape × World) : Prop :=
  ∃ fuel, ∃ witness : Run Memory bundle (privateProgram code publicData execution.1 privateData fuel) execution.2,
    ∃ reference, Decoded witness.ctx execution.2
      (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2 reference

theorem wrong_iff_run (Memory : Type) (bundle : Bundle) {A : Type} (ambient : OracleProgram.Program A) (world : World) :
    Wrong Memory bundle world (run ambient world).run.2 ↔
      ∃ witness : Run Memory bundle ambient world, ∃ reference, Decoded witness.ctx world (run ambient world).run.2 reference := by
  constructor
  · rintro ⟨ctx,memory,calibrated,accepted,observed,wrong⟩
    exact ⟨⟨ctx,calibrated,memory,accepted,observed⟩,wrong⟩
  · rintro ⟨witness,wrong⟩
    exact ⟨witness.ctx,witness.memory,witness.calibrated,witness.accepted,witness.observed,wrong⟩

/-- Acceptance, its observations and the setup decoding are fixed by any
world agreeing with a log that contains them. -/
theorem wrong_replay (Memory : Type) (bundle : Bundle) (world other : World) (log : List Observation)
    (agrees : ObservationReplay.Agrees other log) (wrong : Wrong Memory bundle world log) : Wrong Memory bundle other log := by
  obtain ⟨ctx,memory,calibrated,⟨prior,reached,work,progress,computed⟩,observed,reference,primitive,decoded,output⟩ := wrong
  have same := (OracleProgram.run_replay (program ctx memory)).replay world other
    (fun entry member => agrees entry (observed.subset member))
  exact ⟨ctx,memory,calibrated,⟨prior,reached,work,progress,by rw [same]; exact computed⟩,by rw [same]; exact observed,
    reference,primitive,setupDecoding_replay _ _ world other log agrees _ reference decoded,output⟩

def HistoryWrong (Memory : Type) (bundle : Bundle) (log : List Observation) : Prop :=
  ∃ world, Wrong Memory bundle world log

theorem wrong_iff_history (Memory : Type) (bundle : Bundle) (world : World) (log : List Observation)
    (truthful : ObservationReplay.Agrees world log) : Wrong Memory bundle world log ↔ HistoryWrong Memory bundle log :=
  ⟨fun wrong => ⟨world,wrong⟩,fun ⟨other,wrong⟩ => wrong_replay Memory bundle other world log truthful wrong⟩

/-- The event is measurable for every memory type. -/
theorem wrongOutput_measurable (Memory : Type) (bundle : Bundle) (code : List Instruction)
    (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) :
    MeasurableSet {execution | WrongOutput Memory bundle code publicData privateData execution} := by
  have equal : {execution | WrongOutput Memory bundle code publicData privateData execution} =
      ⋃ fuel : ℕ, {execution : Tape × World | HistoryWrong Memory bundle
        (run (take code publicData execution.1 fuel (initialise code privateData)) execution.2).run.2} := by
    ext execution
    simp only [WrongOutput,Set.mem_ofPred_eq,Set.mem_iUnion]
    refine exists_congr (fun fuel => ?_)
    rw [← wrong_iff_history Memory bundle execution.2 _ ((OracleProgram.run_replay _).truthful execution.2)]
    exact (wrong_iff_run Memory bundle (privateProgram code publicData execution.1 privateData fuel) execution.2).symm
  rw [equal]
  exact MeasurableSet.iUnion (fun fuel => PrivateCoinScores.event_measurable
    (fun tape => OracleProgram.run_replay (take code publicData tape fuel (initialise code privateData)))
    (PrivateCoinByteMachine.take_finiteResult code publicData fuel (initialise code privateData))
    (fun result => HistoryWrong Memory bundle result.2))

/-- The three links of the increment chain that do not concern the key. -/
def Links {Memory : Type} (dummy : Digest) (ctx : Context Memory) (memory : Memory)
    (world : World) (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    {prepared : Prepared} {history : List Observation}
    (view : View dummy (original ctx) world prior reached work prepared history)
    (factors : Factors dummy (original ctx) world prior reached history) : Prop :=
  ∃ size : 2^work.claim.query.length*
      ((ConstructedGoldClassicalExtractionObligations.nativeContext (original ctx) prior reached).input.parameters 0).width.val = 2*1024,
    WrongDigits (nttRoot ctx.runtime.tables) (ConstructedGoldPbsExperiment.claimedAccumulator ctx false) factors ∨
      WrongProduct factors ∨
      WrongTransform (nttRoot ctx.runtime.tables) factors
        (NativeGoldExtractionCandidateCipher.increment
          (ConstructedGoldClassicalExtractionObligations.nativeContext (original ctx) prior reached) work size
          (candidate dummy (original ctx) memory world prior reached work progress computed view radius))

/-- Everything not yet bounded: a wrong-output witness under the honest setup
with a wrong claimed accumulator, an unframed factor opening, or, for source
views of the final coefficient source and of all key-product factors in the
machine history, a wrong digit source, product or result transform. -/
def Residual (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World) : Prop :=
  ∃ fuel, ∃ witness : Run Memory bundle (privateProgram code publicData execution.1 privateData fuel) execution.2,
    ∃ reference, Decoded witness.ctx execution.2
        (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2 reference ∧
      ∃ (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
        (computed : (run (program witness.ctx witness.memory) execution.2).run.1 =
          .verification prior (.verification reached (.verification work (.done progress)))),
        BlindResidual witness.ctx reference ∨ Unframed reached ∨
          ∃ (prepared : Prepared)
            (view : View dummy (original witness.ctx) execution.2 prior reached work prepared
              (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2),
            SourceHistoryOwnerLog.selected (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2
              view.context work.terminal.source.root = view.log ∧
            ∃ factors : Factors dummy (original witness.ctx) execution.2 prior reached
                (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2,
              Links dummy witness.ctx witness.memory execution.2 prior reached work progress computed view factors

/-- The residual is a sub-event of the wrong-output event. -/
theorem residual_wrong (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World)
    (failed : Residual Memory bundle code publicData privateData dummy execution) :
    WrongOutput Memory bundle code publicData privateData execution := by
  obtain ⟨fuel,witness,reference,decoded,_⟩ := failed
  exact ⟨fuel,witness,reference,decoded⟩

/-- Every wrong-output execution under the honest setup is the machine-history
hash event, an opening case outside it, an equality-point case, a hiding or
tail case, or residual. The residual keeps the horizon, run and reference. -/
theorem cases (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World)
    (failed : WrongOutput Memory bundle code publicData privateData execution) :
    (∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution) ∨
      (OpeningCase Memory bundle code publicData privateData dummy execution ∧
        ¬∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution) ∨
      AlgebraicCase Memory bundle decodeTables code publicData privateData dummy execution ∨
      (HidingCase Memory bundle code publicData privateData dummy execution ∨
        TailCase Memory bundle code publicData privateData dummy execution) ∨
      Residual Memory bundle code publicData privateData dummy execution := by
  obtain ⟨fuel,witness,reference,decoded⟩ := failed
  obtain ⟨prior,reached,work,progress,computed⟩ := witness.accepted
  have truthful := (OracleProgram.run_replay (privateProgram code publicData execution.1 privateData fuel)).truthful execution.2
  have residual : ∀ rest, Residual Memory bundle code publicData privateData dummy execution :=
    fun rest => ⟨fuel,witness,reference,decoded,prior,reached,work,progress,computed,rest⟩
  rcases ConstructedGoldPbsAmbientSplit.split dummy witness.ctx witness.memory execution.2 _ truthful witness.observed
      prior reached work progress computed reference decoded.2.2 with
    bad | blind | unframed | ⟨prepared,view,selected,increment | algebraic | opening⟩
  · exact Or.inl ⟨fuel,bad⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (residual (Or.inl blind)))))
  · exact (unframed (ConstructedGoldClassicalExtractionZeroFrames.standard_single witness.ctx witness.memory execution.2
      prior reached work progress computed)).elim
  · rcases ConstructedGoldPbsIncrementSplit.split dummy witness.ctx witness.memory execution.2 _ truthful witness.observed
        prior reached work progress computed view reference increment with
      bad | unframed | root | ⟨factors,size,keys | rest⟩
    · exact Or.inl ⟨fuel,bad⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (residual (Or.inr (Or.inl unframed))))))
    · exact (root decoded.1).elim
    · exact Or.inl ⟨fuel,ConstructedGoldPbsKeyBinding.wrongKeyRows_bad dummy witness.ctx witness.memory execution.2 _ truthful
        prior reached work progress computed factors _ reference.key decoded.2.1.2.2 keys⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (residual (Or.inr (Or.inr ⟨prepared,view,selected,factors,size,rest⟩))))))
  · rcases ConstructedGoldPbsAlgebraicExposure.algebraic_cases dummy witness.ctx witness.memory execution.2 prior reached work
        progress computed view algebraic with equality | hidden | tail
    · exact Or.inr (Or.inr (Or.inl ⟨fuel,witness,prior,reached,work,progress,computed,prepared,view,equality,
        ConstructedGoldPbsSourceMention.standard dummy witness.ctx witness.memory execution.2 prior reached work progress computed view,
        ConstructedGoldPbsTableDecoder.standard witness.ctx witness.memory execution.2 prior reached work progress computed⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨fuel,witness,prior,reached,work,progress,computed,prepared,view,hidden⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr ⟨fuel,witness,prior,reached,work,progress,computed,prepared,view,tail⟩))))
  · by_cases root : ∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution
    · exact Or.inl root
    · exact Or.inr (Or.inl ⟨⟨fuel,witness,prior,reached,work,progress,computed,prepared,view,opening⟩,root⟩)

/-- Partial union bound under the honest setup, with the charged rate
`1/2^159 + (17/2^141 + 1/2^255) + 1/2^240 + ((15/q)^4 + (8*(21/q)^4 + 1/2^159))`
of `ConstructedGoldPbsIncrementResidual.wrongOutput_bound`; no bound is
claimed for the residual. -/
theorem wrongOutput_bound (coins : Measure Tape) (Memory : Type) (bundle : Bundle)
    (code : List Instruction) (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) :
    (coins.prod law) {execution | WrongOutput Memory bundle code publicData privateData execution} ≤
      (ConstructedGoldPbsAlgebraicWork.rate + ConstructedGoldPbsTailWork.rate) *
          PrivateCoinByteWork.expectedWork coins code publicData privateData +
        (coins.prod law) {execution | Residual Memory bundle code publicData privateData dummy execution} := by
  have cover : {execution | WrongOutput Memory bundle code publicData privateData execution} ⊆
      {execution | ∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution} ∪
        ({execution | OpeningCase Memory bundle code publicData privateData dummy execution ∧
            ¬∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution} ∪
          ({execution | AlgebraicCase Memory bundle decodeTables code publicData privateData dummy execution} ∪
            ({execution | HidingCase Memory bundle code publicData privateData dummy execution ∨
                TailCase Memory bundle code publicData privateData dummy execution} ∪
              {execution | Residual Memory bundle code publicData privateData dummy execution}))) :=
    fun execution failed => cases Memory bundle code publicData privateData dummy execution failed
  apply (measure_mono cover).trans
  apply (measure_union_le _ _).trans
  apply (add_le_add (PrivateCoinSharedHash.lifetime_bound coins code publicData privateData dummy)
    ((measure_union_le _ _).trans (add_le_add
      (ConstructedGoldPbsOpeningWork.openingCase_bound coins Memory bundle code publicData privateData dummy)
      ((measure_union_le _ _).trans (add_le_add
        (ConstructedGoldPbsAlgebraicWork.algebraicCase_bound coins Memory bundle decodeTables code publicData privateData dummy)
        ((measure_union_le _ _).trans (add_le_add
          (ConstructedGoldPbsTailWork.zeroCase_bound coins Memory bundle code publicData privateData dummy) le_rfl))))))).trans
  exact le_of_eq (by
    simp only [ConstructedGoldPbsAlgebraicWork.rate,ConstructedGoldPbsOpeningWork.rate,ConstructedGoldPbsResidualWork.rate]
    ring)

/-- The same statement at the `2^128` scale, with the terms of
`ConstructedGoldPbsIncrementResidual.wrongOutput_work_128`. -/
theorem wrongOutput_work_128 (coins : Measure Tape) (Memory : Type) (bundle : Bundle)
    (code : List Instruction) (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) :
    (2 : ENNReal)^128 * (coins.prod law) {execution | WrongOutput Memory bundle code publicData privateData execution} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^8 +
        PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^112 +
        (PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^112 +
          (PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^107 +
            PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^31)) +
        (2 : ENNReal)^128 * (coins.prod law)
          {execution | Residual Memory bundle code publicData privateData dummy execution} := by
  have scale (low high : ℕ) (split : low = 128+high) : (2 : ENNReal)^128 * (1/(2 : ENNReal)^low) = (2^high : ENNReal)⁻¹ := by
    subst split
    rw [one_div,pow_add,ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_mul]
  have first : (2 : ENNReal)^128 * ConstructedGoldPbsOpeningWork.rate ≤ (2^8 : ENNReal)⁻¹ :=
    (mul_le_mul' le_rfl ConstructedGoldPbsOpeningWork.rate_le).trans (le_of_eq (scale 136 8 rfl))
  have tail : (2 : ENNReal)^128 * (ConstructedGoldPbsTailWork.rate *
        PrivateCoinByteWork.expectedWork coins code publicData privateData) ≤
      (2^112 : ENNReal)⁻¹ * PrivateCoinByteWork.expectedWork coins code publicData privateData +
        ((2^107 : ENNReal)⁻¹ * PrivateCoinByteWork.expectedWork coins code publicData privateData +
          (2^31 : ENNReal)⁻¹ * PrivateCoinByteWork.expectedWork coins code publicData privateData) := by
    calc
      _ ≤ (2 : ENNReal)^128 * ((1/(2 : ENNReal)^240 + (1/(2 : ENNReal)^235 + 1/(2 : ENNReal)^159)) *
          PrivateCoinByteWork.expectedWork coins code publicData privateData) :=
        mul_le_mul' le_rfl (mul_le_mul' ConstructedGoldPbsTailWork.rate_le le_rfl)
      _ = ((2 : ENNReal)^128 * (1/(2 : ENNReal)^240)) * PrivateCoinByteWork.expectedWork coins code publicData privateData +
          (((2 : ENNReal)^128 * (1/(2 : ENNReal)^235)) * PrivateCoinByteWork.expectedWork coins code publicData privateData +
            ((2 : ENNReal)^128 * (1/(2 : ENNReal)^159)) * PrivateCoinByteWork.expectedWork coins code publicData privateData) := by
        ring
      _ = _ := by rw [scale 240 112 rfl,scale 235 107 rfl,scale 159 31 rfl]
  calc
    _ ≤ (2 : ENNReal)^128 * ((ConstructedGoldPbsAlgebraicWork.rate + ConstructedGoldPbsTailWork.rate) *
          PrivateCoinByteWork.expectedWork coins code publicData privateData +
        (coins.prod law) {execution | Residual Memory bundle code publicData privateData dummy execution}) :=
      mul_le_mul' le_rfl (wrongOutput_bound coins Memory bundle code publicData privateData dummy)
    _ = ((2 : ENNReal)^128 * ConstructedGoldPbsOpeningWork.rate) * PrivateCoinByteWork.expectedWork coins code publicData privateData +
        ((2 : ENNReal)^128 * (1/(2 : ENNReal)^240)) * PrivateCoinByteWork.expectedWork coins code publicData privateData +
        (2 : ENNReal)^128 * (ConstructedGoldPbsTailWork.rate * PrivateCoinByteWork.expectedWork coins code publicData privateData) +
        (2 : ENNReal)^128 * (coins.prod law) {execution | Residual Memory bundle code publicData privateData dummy execution} := by
      simp only [ConstructedGoldPbsAlgebraicWork.rate]
      ring
    _ ≤ (2^8 : ENNReal)⁻¹ * PrivateCoinByteWork.expectedWork coins code publicData privateData +
        (2^112 : ENNReal)⁻¹ * PrivateCoinByteWork.expectedWork coins code publicData privateData +
        ((2^112 : ENNReal)⁻¹ * PrivateCoinByteWork.expectedWork coins code publicData privateData +
          ((2^107 : ENNReal)⁻¹ * PrivateCoinByteWork.expectedWork coins code publicData privateData +
            (2^31 : ENNReal)⁻¹ * PrivateCoinByteWork.expectedWork coins code publicData privateData)) +
        (2 : ENNReal)^128 * (coins.prod law) {execution | Residual Memory bundle code publicData privateData dummy execution} :=
      add_le_add (add_le_add (add_le_add (mul_le_mul' first le_rfl) (le_of_eq (by rw [scale 240 112 rfl]))) tail) le_rfl
    _ = _ := by
      simp only [div_eq_mul_inv]
      ring

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsSetupResidual
