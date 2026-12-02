module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExperiment
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSourceOutput
public import FormalProof4FHE.HasteBoots.CanonicalPBSStageComposition
@[expose] public section

/-! Deterministic stage split of a wrong output of the calibrated native
Goldilocks PBS verifier. For one accepted run and one reference key, input
and stride, a claimed output different from the corrected reference evaluator
leaves a wrong claimed final accumulator, a wrong source-decoded key-switch
increment, or the existing final-extraction events. The reference is
arbitrary: neither residual is bounded here, and no binding of the reference
to the verifier's key roots or statement is used or claimed. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsStageSplit
open ConstructedGoldPbsExperiment (Reference claimedOutput claimedAccumulator ciphertext)
open ConstructedGoldClassicalStandardEntry (Context program original)
open ConstructedGoldClassicalKeySwitchEntry (Prefix)
open ConstructedGoldClassicalExtractionObligations (nativeContext)
open ConstructedGoldClassicalExtractionOrigin (context)
open ConstructedGoldClassicalExtractionSource (View candidate)
open ConstructedGoldClassicalExtractionSourceOutput (radius OpeningError Coverage)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work shape)
open NativeGoldRelationOpenings (Progress)
open NativeGoldPackedShape (Admitted)
open NativeGoldKeySwitchMeaning (address cipher output)
open NativeGoldExtractionRecovery (Algebraic)
open NativeFieldRepresentation (GoldWord goldValue)
open NativeFields (goldilocksModulus)
open NativeBlindRotation (Cipher)
open NativeRootMessage (Digest)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

/-- The bounded accumulator view is the total raw-word reader. -/
theorem cipher_getD (n : ℕ) (words other : List GoldWord) (size : words.length = 2*n) (same : words = other) :
    cipher n words size = fun half index => goldValue (other.getD (address n half index) 0) := by
  subst same
  funext half index
  have bound : address n half index < words.length := by rw [size]; exact NativeGoldKeySwitchMeaning.address_bound _ _ _
  simp only [cipher,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem bound,Option.getD_some]

/-- The bounded output view is the total raw-word reader. -/
theorem output_getD (input : NativeGoldKeySwitchWire.Input) (size : input.outputA.val.length = input.key.config.lwe.val) :
    output input size = ⟨fun index => goldValue (input.outputA.val.getD index.val 0),goldValue input.outputB⟩ := by
  have mask : (output input size).mask = fun index => goldValue (input.outputA.val.getD index.val 0) := by
    funext index
    have bound : index.val < input.outputA.val.length := by rw [size]; exact index.isLt
    simp only [output,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem bound,Option.getD_some]
  rw [← mask]
  rfl

/-- (a) The proof's final accumulator is not the reference blind rotation. -/
def BlindResidual {Memory : Type} (ctx : Context Memory) (reference : Reference) : Prop :=
  claimedAccumulator ctx ≠ reference.accumulator

/-- (b) The increment decoded from the actual single-PCS coefficient source is
not the canonical signed key-switch increment of the claimed accumulator. -/
def IncrementResidual {Memory : Type} (dummy : Digest) (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    {prepared : NativeGoldPcsWorkers.Prepared} (view : View dummy (original ctx) memory world prior reached work prepared)
    (reference : Reference) : Prop :=
  ∃ size : 2^work.claim.query.length*((nativeContext (original ctx) prior reached).input.parameters 0).width.val = 2*1024,
    (NativeGoldExtractionCandidateCipher.increment (nativeContext (original ctx) prior reached) work size
      (candidate dummy (original ctx) memory world prior reached work progress computed view radius) :
        Cipher goldilocksModulus 1024) ≠
      CanonicalKeySwitch.increment 5 reference.key.switching (claimedAccumulator ctx false)

/-- The ZeroCheck part of the existing extraction coverage, with its original
witnesses requantified. -/
def AlgebraicResidual {Memory : Type} (dummy : Digest) (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    {prepared : NativeGoldPcsWorkers.Prepared} (view : View dummy (original ctx) memory world prior reached work prepared) : Prop :=
  let native := nativeContext (original ctx) prior reached
  ∃ info, ∃ admitted : Admitted (shape native), ∃ draw first claim points,
    ∃ facts : NativeGoldSingleFirstData.Facts world (shape native) native.input.proof.extraction.zero work.machine.inner draw first claim points,
      ∃ (count : native.input.proof.extraction.zero.first.val.length = (shape native).width.val)
        (widths : ∀ message ∈ native.input.proof.extraction.zero.first.val, message.val.length = info.degree+1),
        Algebraic native world work info admitted draw first claim points facts count widths
          (candidate dummy (original ctx) memory world prior reached work progress computed view radius)

/-- (c) The event of `ConstructedGoldClassicalExtractionSourceOutput.initialized`
with the wrong-increment branch replaced by `IncrementResidual`. -/
def SourceResidual {Memory : Type} (dummy : Digest) (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    (reference : Reference) : Prop :=
  ¬SingleOpeningAvailability.Framed (context (original ctx) prior reached work) ∨
    NativeRootFamilyLifetime.Bad dummy (run (program ctx memory) world).run.2 ∨
    ∃ (prepared : NativeGoldPcsWorkers.Prepared) (view : View dummy (original ctx) memory world prior reached work prepared),
      SourceHistoryOwnerLog.selected (run (program ctx memory) world).run.2 view.context work.terminal.source.root = view.log ∧
      (IncrementResidual dummy ctx memory world prior reached work progress computed view reference ∨
        AlgebraicResidual dummy ctx memory world prior reached work progress computed view ∨
        OpeningError dummy (original ctx) memory world prior reached work view)

/-- A wrong claimed output of an accepted calibrated run is a wrong claimed
accumulator, a wrong source increment, or a final-extraction event. -/
theorem split {Memory : Type} (dummy : Digest) (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    (reference : Reference) (wrong : claimedOutput ctx.statement ≠ reference.output) :
    BlindResidual ctx reference ∨ SourceResidual dummy ctx memory world prior reached work progress computed reference := by
  by_cases blind : claimedAccumulator ctx = reference.accumulator
  · right
    obtain ⟨prepared,_,_,_,_,residual⟩ :=
      ConstructedGoldClassicalExtractionSourceOutput.initialized dummy (original ctx) memory world prior reached work progress computed
    rcases residual with framing | bad | ⟨view,selected,coverage⟩
    · exact Or.inl framing
    · exact Or.inr (Or.inl bad)
    · refine Or.inr (Or.inr ⟨prepared,view,selected,?_⟩)
      obtain ⟨info,_,_,_,_,admitted,draw,first,claim,points,facts,_,_,count,widths,shapeBound,nonzero,size,final⟩ := coverage
      obtain ⟨accSize,outSize,reduce⟩ := final 5 13 reference.key.switching
      have sources := ConstructedGoldClassicalKeySwitchEntry.initialized_sources (original ctx) memory world prior reached work progress computed
      have accumulator : cipher 1024 (nativeContext (original ctx) prior reached).input.accumulator.val accSize = claimedAccumulator ctx :=
        cipher_getD 1024 _ _ accSize (congrArg (·.val) sources.1)
      have claimed : output (nativeContext (original ctx) prior reached).input outSize = claimedOutput ctx.statement :=
        output_getD _ outSize
      have differs : claimedOutput ctx.statement ≠ NativeKeySwitch.extract (by decide : 728 ≤ 1024)
          (CanonicalKeySwitch.switch 5 reference.key.switching (NativePBS.bias (claimedAccumulator ctx))) := by
        rw [blind]
        exact wrong
      rw [← accumulator,← claimed] at differs
      rcases reduce differs with increment | algebraic | opening
      · left
        refine ⟨size,?_⟩
        rw [← accumulator]
        exact increment
      · exact Or.inr (Or.inl ⟨info,admitted,draw,first,claim,points,facts,count,widths,algebraic⟩)
      · exact Or.inr (Or.inr opening)
  · exact Or.inl blind

/-- The pure stage composition shows the split is tight on the reference side:
correct accumulator, increment and extraction constraints give the reference output. -/
theorem reference_output (reference : Reference) (accumulator increment : Cipher goldilocksModulus 1024)
    (output : NativePublic.Ciphertext goldilocksModulus 728)
    (blind : accumulator = reference.accumulator)
    (signedIncrement : increment = CanonicalKeySwitch.increment 5 reference.key.switching (accumulator false))
    (extraction : CanonicalKeySwitch.Extraction (by decide : 728 ≤ 1024) (NativePBS.bias accumulator) increment output) :
    output = reference.output :=
  CanonicalPBSStageComposition.output_eq_evaluate 8 5 reference.stride _ reference.key reference.input accumulator increment output
    blind signedIncrement extraction

/-- Every wrong-output execution of the private-coin experiment contains, at
some horizon, an observed accepted run with one of the residuals. -/
theorem wrongOutput_split (Memory : Type) (bundle : ClassicalGoldRoleBundle.Bundle)
    (decoding : ConstructedGoldPbsExperiment.Decoding) (code : List PrivateCoinByteMachine.Instruction)
    (publicData : InputIndexedOracle.Input) (privateData : ClosedByteMachine.Tape → InputIndexedOracle.Input) (dummy : Digest)
    (execution : PrivateCoinReplay.Tape × World)
    (failed : ConstructedGoldPbsExperiment.WrongOutput Memory bundle decoding code publicData privateData execution) :
    ∃ fuel, ∃ witness : ConstructedGoldPbsExperiment.Run Memory bundle
        (InterpreterScalarLifetime.privateProgram code publicData execution.1 privateData fuel) execution.2,
      ∃ reference, decoding (ConstructedGoldPbsExperiment.publicFields witness.ctx) reference ∧
        ∃ (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
          (computed : (run (program witness.ctx witness.memory) execution.2).run.1 =
            .verification prior (.verification reached (.verification work (.done progress)))),
          BlindResidual witness.ctx reference ∨
            SourceResidual dummy witness.ctx witness.memory execution.2 prior reached work progress computed reference := by
  obtain ⟨fuel,witness,reference,decoded,wrong⟩ := failed
  obtain ⟨prior,reached,work,progress,computed⟩ := witness.accepted
  exact ⟨fuel,witness,reference,decoded,prior,reached,work,progress,computed,
    split dummy witness.ctx witness.memory execution.2 prior reached work progress computed reference wrong⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsStageSplit
