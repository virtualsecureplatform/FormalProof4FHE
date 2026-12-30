module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsAmbientSplit
public import FormalProof4FHE.HasteBoots.PrivateCoinSharedHash
@[expose] public section

/-! First probabilistic step for the wrong-output event of the calibrated
native Goldilocks PBS verifier. The shared hash `Bad` of the attacker
machine's own history is charged to specified work by the existing
`PrivateCoinSharedHash.lifetime_bound`; every other case of the ambient stage
split is collected in one execution-level `Residual`, tied to the same
horizon, run, reference and acceptance witnesses.

Claimed: the inclusion of wrong outputs in the two events and the resulting
partial union bound. Not claimed: any bound for `Residual` (wrong claimed
accumulator, single-opening framing, and the increment, ZeroCheck and opening
events of the source frozen in the machine history). `decoding` remains a free
parameter, and the hash event is that of the machine history, not the
verifier-local event of `ConstructedGoldPbsStageSplit.SourceResidual`.
`ConstructedGoldPbsFramedResidual` removes the framing case and
`ConstructedGoldPbsOpeningWork` charges the opening event. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsResidualWork
open ConstructedGoldPbsExperiment (Run Decoding WrongOutput publicFields claimedOutput)
open ConstructedGoldPbsStageSplit (BlindResidual)
open ConstructedGoldPbsAmbientSplit (ViewResidual)
open ClassicalGoldRoleBundle (Bundle)
open ConstructedGoldClassicalStandardEntry (program original)
open ConstructedGoldClassicalKeySwitchEntry (Prefix)
open ConstructedGoldClassicalExtractionOrigin (context)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work)
open NativeGoldRelationOpenings (Progress)
open NativeRootMessage (Digest)
open InputIndexedOracle (Input World law)
open OracleProgram (run)
open PrivateCoinReplay (Tape)
open PrivateCoinByteMachine (Instruction)
open InterpreterScalarLifetime (privateProgram)
open MeasureTheory
noncomputable section

/-- The shared-hash rate of `PrivateCoinSharedHash`, namely `1/2^159`. -/
def rate : ENNReal := PrivateCoinSharedHash.rate

theorem rate_eq : rate = 1/(2 : ENNReal)^159 := rfl

/-- A wrong-output witness at a horizon whose machine history is root-family `Bad`. -/
def RootBad (Memory : Type) (bundle : Bundle) (decoding : Decoding) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World) : Prop :=
  ∃ fuel, ∃ witness : Run Memory bundle (privateProgram code publicData execution.1 privateData fuel) execution.2,
    ∃ reference, decoding (publicFields witness.ctx) reference ∧ claimedOutput witness.ctx.statement ≠ reference.output ∧
      NativeRootFamilyLifetime.Bad dummy (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2

/-- The event is contained in the machine-history hash failure. -/
theorem rootBad_root (Memory : Type) (bundle : Bundle) (decoding : Decoding) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World)
    (failed : RootBad Memory bundle decoding code publicData privateData dummy execution) :
    ∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution := by
  obtain ⟨fuel,_,_,_,_,bad⟩ := failed
  exact ⟨fuel,bad⟩

theorem rootBad_bound (coins : Measure Tape) (Memory : Type) (bundle : Bundle) (decoding : Decoding) (code : List Instruction)
    (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) :
    (coins.prod law) {execution | RootBad Memory bundle decoding code publicData privateData dummy execution} ≤
      rate * PrivateCoinByteWork.expectedWork coins code publicData privateData := by
  rw [mul_comm]
  exact (measure_mono (fun ⦃run⦄ => rootBad_root Memory bundle decoding code publicData privateData dummy run)).trans
    (PrivateCoinSharedHash.lifetime_bound coins code publicData privateData dummy)

/-- Everything not yet bounded: a wrong-output witness at a horizon with a
wrong claimed accumulator, an unframed final opening, or an increment,
ZeroCheck or opening event of the source frozen in the machine history. -/
def Residual (Memory : Type) (bundle : Bundle) (decoding : Decoding) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World) : Prop :=
  ∃ fuel, ∃ witness : Run Memory bundle (privateProgram code publicData execution.1 privateData fuel) execution.2,
    ∃ reference, decoding (publicFields witness.ctx) reference ∧ claimedOutput witness.ctx.statement ≠ reference.output ∧
      ∃ (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
        (computed : (run (program witness.ctx witness.memory) execution.2).run.1 =
          .verification prior (.verification reached (.verification work (.done progress)))),
        BlindResidual witness.ctx reference ∨
          ¬SingleOpeningAvailability.Framed (context (original witness.ctx) prior reached work) ∨
          ViewResidual dummy witness.ctx witness.memory execution.2
            (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2
            prior reached work progress computed reference

/-- The residual is a sub-event of the wrong-output event. -/
theorem residual_wrong (Memory : Type) (bundle : Bundle) (decoding : Decoding) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World)
    (failed : Residual Memory bundle decoding code publicData privateData dummy execution) :
    WrongOutput Memory bundle decoding code publicData privateData execution := by
  obtain ⟨fuel,witness,reference,decoded,wrong,_⟩ := failed
  exact ⟨fuel,witness,reference,decoded,wrong⟩

/-- Every wrong-output execution is a machine-history hash failure or residual. -/
theorem wrongOutput_cases (Memory : Type) (bundle : Bundle) (decoding : Decoding) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World)
    (failed : WrongOutput Memory bundle decoding code publicData privateData execution) :
    RootBad Memory bundle decoding code publicData privateData dummy execution ∨
      Residual Memory bundle decoding code publicData privateData dummy execution := by
  obtain ⟨fuel,witness,reference,decoded,wrong⟩ := failed
  obtain ⟨prior,reached,work,progress,computed⟩ := witness.accepted
  rcases ConstructedGoldPbsAmbientSplit.split dummy witness.ctx witness.memory execution.2
      (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2
      ((OracleProgram.run_replay (privateProgram code publicData execution.1 privateData fuel)).truthful execution.2)
      witness.observed prior reached work progress computed reference wrong with bad | rest
  · exact Or.inl ⟨fuel,witness,reference,decoded,wrong,bad⟩
  · exact Or.inr ⟨fuel,witness,reference,decoded,wrong,prior,reached,work,progress,computed,rest⟩

/-- Partial union bound: the hash term is charged to expected specified work;
no bound is claimed for the residual term. -/
theorem wrongOutput_bound (coins : Measure Tape) (Memory : Type) (bundle : Bundle) (decoding : Decoding) (code : List Instruction)
    (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) :
    (coins.prod law) {execution | WrongOutput Memory bundle decoding code publicData privateData execution} ≤
      rate * PrivateCoinByteWork.expectedWork coins code publicData privateData +
        (coins.prod law) {execution | Residual Memory bundle decoding code publicData privateData dummy execution} := by
  have cover : {execution | WrongOutput Memory bundle decoding code publicData privateData execution} ⊆
      {execution | RootBad Memory bundle decoding code publicData privateData dummy execution} ∪
        {execution | Residual Memory bundle decoding code publicData privateData dummy execution} :=
    fun execution failed => wrongOutput_cases Memory bundle decoding code publicData privateData dummy execution failed
  exact (measure_mono cover).trans ((measure_union_le _ _).trans
    (add_le_add (rootBad_bound coins Memory bundle decoding code publicData privateData dummy) le_rfl))

/-- The same statement at the `2^128` scale of the neighbouring work theorems. -/
theorem wrongOutput_work_128 (coins : Measure Tape) (Memory : Type) (bundle : Bundle) (decoding : Decoding)
    (code : List Instruction) (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) :
    (2 : ENNReal)^128 * (coins.prod law) {execution | WrongOutput Memory bundle decoding code publicData privateData execution} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^31 +
        (2 : ENNReal)^128 * (coins.prod law) {execution | Residual Memory bundle decoding code publicData privateData dummy execution} := by
  have scale : (2 : ENNReal)^128 * rate = (2^31 : ENNReal)⁻¹ := by
    have split : (2 : ENNReal)^159 = 2^128 * 2^31 := by rw [← pow_add]
    rw [rate_eq,one_div,split,ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_mul]
  calc
    _ ≤ (2 : ENNReal)^128 * (rate * PrivateCoinByteWork.expectedWork coins code publicData privateData +
        (coins.prod law) {execution | Residual Memory bundle decoding code publicData privateData dummy execution}) :=
      mul_le_mul' le_rfl (wrongOutput_bound coins Memory bundle decoding code publicData privateData dummy)
    _ = _ := by rw [mul_add,← mul_assoc,scale,div_eq_mul_inv,mul_comm (2^31 : ENNReal)⁻¹]

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsResidualWork
