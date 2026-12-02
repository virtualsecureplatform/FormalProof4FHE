module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsProductResidual
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsProductCandidates
@[expose] public section

/-! The equality-point event of the key-product ZeroCheck of the calibrated
native Goldilocks PBS verifier is charged to specified work. At the first
read of the equality stream of the product ZeroCheck, the relation instance
`ConstructedGoldPbsProductCandidates.candidates` decodes the shape and the 27
ordered source keys from the stream input and reads the factor tables with
the owner logs selected before the read; for factor views in the machine
history these are the candidate tables `source factors`. `FirstReadMissKernel`
bounds the event for all tapes and horizons; no hash event is used.

Claimed: the bound `expectedWork/2^240` for `Case EqualityEvent` (the exact
kernel rate is `8*(8/q)^4` per first-read candidate, one candidate per
stream), the pointwise split of the previous residual, and the partial union
bound with the residual `Residual ZeroEvent`, whose product disjunct keeps
only the first-reduction hiding event and the tail-round root event. Not
claimed: any bound for that residual. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsProductEqualityWork
open ConstructedGoldPbsExperiment (Run)
open ConstructedGoldPbsSetupResidual (Decoded WrongOutput)
open ConstructedGoldPbsStageSplit (BlindResidual)
open ConstructedGoldPbsAmbientSplit (View candidate)
open ConstructedGoldPbsIncrementSplit (Factors nttRoot WrongDigits WrongTransform)
open ConstructedGoldPbsProductExposure (source Algebraic)
open ConstructedGoldPbsProductCandidates (candidates)
open ConstructedGoldClassicalExtractionSourceOutput (radius)
open ClassicalGoldRoleBundle (Bundle)
open ConstructedGoldClassicalStandardEntry (Context program original)
open ConstructedGoldClassicalKeySwitchEntry (Prefix)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work)
open NativeGoldRelationOpenings (Progress)
open NativeGoldPcsWorkers (Prepared)
open NativeGoldPackedZeroFieldInvariant (fieldPhase)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open InputIndexedOracle (Input World law)
open OracleProgram (Program run)
open PrivateCoinReplay (Tape)
open PrivateCoinByteMachine (Instruction)
open InterpreterScalarLifetime (privateProgram)
open MeasureTheory
noncomputable section

/-- An event of the factor views of an accepted run. -/
abbrev FactorEvent (Memory : Type) (dummy : Digest) :=
  ∀ (ctx : Context Memory) (world : World) (prior : Prefix Memory) (reached : Reached Memory) (history : List Observation),
    Factors dummy (original ctx) world prior reached history → Prop

/-- The candidate tables miss the equality points of the product ZeroCheck. -/
def EqualityEvent (Memory : Type) (dummy : Digest) : FactorEvent Memory dummy :=
  fun _ _ _ reached _ factors => ∃ admitted points count widths,
    reached.product.machine.inner.state.equalities = [points] ∧
    NativeGoldSingleZeroRecovery.EqualityMiss reached.product.context.shape admitted points count widths (source factors)

/-- First-reduction hiding of the product ZeroCheck for the candidate tables. -/
def HidingEvent (Memory : Type) (dummy : Digest) : FactorEvent Memory dummy :=
  fun _ world _ reached _ factors => ∃ info, ∃ admitted : NativeGoldPackedShape.Admitted reached.product.context.shape,
    ∃ draw first initial points,
      ∃ facts : NativeGoldSingleFirstData.Facts world reached.product.context.shape reached.product.context.proof.zero
          reached.product.machine.inner draw first initial points,
        ∃ (count : reached.product.context.proof.zero.first.val.length = reached.product.context.shape.width.val)
          (widths : ∀ message ∈ reached.product.context.proof.zero.first.val, message.val.length = info.degree+1),
          NativeGoldSingleZeroRecovery.FirstHiding world reached.product.context.shape reached.product.context.proof.zero
            reached.product.machine.inner info admitted draw first initial points facts count widths (source factors)

/-- Tail-round root event of the product ZeroCheck for the candidate tables. -/
def TailEvent (Memory : Type) (dummy : Digest) : FactorEvent Memory dummy :=
  fun _ world _ reached _ factors => ∃ info, ∃ admitted : NativeGoldPackedShape.Admitted reached.product.context.shape,
    ∃ draw first initial points,
      ∃ facts : NativeGoldSingleFirstData.Facts world reached.product.context.shape reached.product.context.proof.zero
          reached.product.machine.inner draw first initial points,
        NativeGoldSingleTailRecovery.RootEvent world reached.product.context.shape reached.product.context.proof.zero
          reached.product.machine.inner info admitted
          (NativeGoldSingleFirstTailSource.reduced world reached.product.context.shape reached.product.context.proof.zero
            reached.product.machine.inner draw first initial points facts (source factors))

/-- The hiding event or the tail-round root event. -/
def ZeroEvent (Memory : Type) (dummy : Digest) : FactorEvent Memory dummy :=
  fun ctx world prior reached history factors =>
    HidingEvent Memory dummy ctx world prior reached history factors ∨ TailEvent Memory dummy ctx world prior reached history factors

/-- `Algebraic` is one of the three events. -/
theorem algebraic_cases {Memory : Type} {dummy : Digest} (ctx : Context Memory) (world : World) (prior : Prefix Memory)
    (reached : Reached Memory) (history : List Observation) (factors : Factors dummy (original ctx) world prior reached history)
    (failed : Algebraic factors) :
    EqualityEvent Memory dummy ctx world prior reached history factors ∨
      ZeroEvent Memory dummy ctx world prior reached history factors := by
  obtain ⟨info,admitted,draw,first,initial,points,facts,count,widths,equality | hidden | tail⟩ := failed
  · exact Or.inl ⟨admitted,points,facts.equalityCount,facts.equalityWidths,facts.equalities,equality⟩
  · exact Or.inr (Or.inl ⟨info,admitted,draw,first,initial,points,facts,count,widths,hidden⟩)
  · exact Or.inr (Or.inr ⟨info,admitted,draw,first,initial,points,facts,tail⟩)

/-- At some horizon the machine history contains an accepted calibrated run
and views of all key-product factors with the event. -/
def Case (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (event : FactorEvent Memory dummy)
    (execution : Tape × World) : Prop :=
  ∃ fuel, ∃ witness : Run Memory bundle (privateProgram code publicData execution.1 privateData fuel) execution.2,
    ∃ (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
      (_ : (run (program witness.ctx witness.memory) execution.2).run.1 =
        .verification prior (.verification reached (.verification work (.done progress))))
      (factors : Factors dummy (original witness.ctx) execution.2 prior reached
        (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2),
      event witness.ctx execution.2 prior reached _ factors

/-- The residual of `ConstructedGoldPbsProductResidual` with the product
disjunct `Algebraic` replaced by `event`. -/
def Residual (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (event : FactorEvent Memory dummy)
    (execution : Tape × World) : Prop :=
  ∃ fuel, ∃ witness : Run Memory bundle (privateProgram code publicData execution.1 privateData fuel) execution.2,
    ∃ reference, Decoded witness.ctx execution.2
        (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2 reference ∧
      ∃ (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
        (computed : (run (program witness.ctx witness.memory) execution.2).run.1 =
          .verification prior (.verification reached (.verification work (.done progress)))),
        BlindResidual witness.ctx reference ∨
          ∃ (prepared : Prepared)
            (view : View dummy (original witness.ctx) execution.2 prior reached work prepared
              (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2),
            SourceHistoryOwnerLog.selected (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2
              view.context work.terminal.source.root = view.log ∧
            ∃ factors : Factors dummy (original witness.ctx) execution.2 prior reached
                (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2,
              ∃ size : 2^work.claim.query.length*
                  ((ConstructedGoldClassicalExtractionObligations.nativeContext (original witness.ctx) prior reached).input.parameters 0).width.val = 2*1024,
                WrongDigits (nttRoot witness.ctx.runtime.tables) (ConstructedGoldPbsExperiment.claimedAccumulator witness.ctx false) factors ∨
                  event witness.ctx execution.2 prior reached _ factors ∨
                  WrongTransform (nttRoot witness.ctx.runtime.tables) factors
                    (NativeGoldExtractionCandidateCipher.increment
                      (ConstructedGoldClassicalExtractionObligations.nativeContext (original witness.ctx) prior reached) work size
                      (candidate dummy (original witness.ctx) witness.memory execution.2 prior reached work progress computed view radius))

/-- A residual whose event is one of two events is a case of the first or a
residual of the second. -/
theorem residual_split (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (event first second : FactorEvent Memory dummy)
    (split : ∀ ctx world prior reached history factors, event ctx world prior reached history factors →
      first ctx world prior reached history factors ∨ second ctx world prior reached history factors)
    (execution : Tape × World) (failed : Residual Memory bundle code publicData privateData dummy event execution) :
    Case Memory bundle code publicData privateData dummy first execution ∨
      Residual Memory bundle code publicData privateData dummy second execution := by
  obtain ⟨fuel,witness,reference,decoded,prior,reached,work,progress,computed,blind | rest⟩ := failed
  · exact Or.inr ⟨fuel,witness,reference,decoded,prior,reached,work,progress,computed,Or.inl blind⟩
  · obtain ⟨prepared,view,selected,factors,size,digits | product | transform⟩ := rest
    · exact Or.inr ⟨fuel,witness,reference,decoded,prior,reached,work,progress,computed,
        Or.inr ⟨prepared,view,selected,factors,size,Or.inl digits⟩⟩
    · rcases split _ _ _ _ _ _ product with one | two
      · exact Or.inl ⟨fuel,witness,prior,reached,work,progress,computed,factors,one⟩
      · exact Or.inr ⟨fuel,witness,reference,decoded,prior,reached,work,progress,computed,
          Or.inr ⟨prepared,view,selected,factors,size,Or.inr (Or.inl two)⟩⟩
    · exact Or.inr ⟨fuel,witness,reference,decoded,prior,reached,work,progress,computed,
        Or.inr ⟨prepared,view,selected,factors,size,Or.inr (Or.inr transform)⟩⟩

/-- The previous residual is the residual of `Algebraic`. -/
theorem residual_algebraic (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World)
    (failed : ConstructedGoldPbsProductResidual.Residual Memory bundle code publicData privateData dummy execution) :
    Residual Memory bundle code publicData privateData dummy (fun _ _ _ _ _ factors => Algebraic factors) execution := by
  obtain ⟨fuel,witness,reference,decoded,prior,reached,work,progress,computed,blind | rest⟩ := failed
  · exact ⟨fuel,witness,reference,decoded,prior,reached,work,progress,computed,Or.inl blind⟩
  · obtain ⟨prepared,view,selected,factors,size,links⟩ := rest
    exact ⟨fuel,witness,reference,decoded,prior,reached,work,progress,computed,Or.inr ⟨prepared,view,selected,factors,size,links⟩⟩

/-- Slice family of the product instance on the product geometry. -/
abbrev family (bundle : Bundle) (dummy : Digest) : FirstReadMissKernel.Family 4 8 :=
  NativeGoldRelationCandidates.family (candidates bundle dummy) 4 8

/-- The equality-point event of factor views in an ambient history is a
kernel event of the ambient program. -/
theorem equality_event {Memory A : Type} (dummy : Digest) (ctx : Context Memory) (memory : Memory) (world : World)
    (outer : Program A) (observed : (run (program ctx memory) world).run.2.Sublist (run outer world).run.2)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    (factors : Factors dummy (original ctx) world prior reached (run outer world).run.2)
    (failed : EqualityEvent Memory dummy ctx world prior reached _ factors) :
    FirstReadMissKernel.Event (family ctx.bundle dummy) outer world := by
  obtain ⟨admitted,points,count,widths,stored,miss⟩ := failed
  have shaped := ConstructedGoldPbsProductEqualityExposure.geometry (original ctx) memory world prior reached work progress computed
  obtain ⟨draw,otherPoints,facts,⟨first⟩,_,event⟩ := ConstructedGoldPbsProductEqualityExposure.ambient (original ctx) memory world
    outer observed prior reached work progress computed
  have decoded := ConstructedGoldPbsProductCandidates.equality_decoded memory work progress computed draw otherPoints facts
  have listed := ConstructedGoldPbsProductCandidates.member memory outer work progress computed
    (ConstructedGoldPbsIncrementSplit.standard_digits ctx memory world prior reached work progress computed) factors first decoded
  exact NativeGoldRelationCandidates.equality_event (candidates ctx.bundle dummy) 4 8 outer world _ first
    reached.product.context.shape (source factors) listed admitted shaped.1 (by rw [shaped.2])
    (FirstReadMissKernel.missed_of_phase _ (fieldPhase draw.request) world rfl (event admitted _ points count widths stored miss))

theorem equalityCase_event (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World)
    (failed : Case Memory bundle code publicData privateData dummy (EqualityEvent Memory dummy) execution) :
    ∃ fuel, FirstReadMissKernel.Joint (family bundle dummy) code publicData privateData fuel execution := by
  obtain ⟨fuel,⟨ctx,calibrated,memory,_,observed⟩,prior,reached,work,progress,computed,factors,equality⟩ := failed
  subst calibrated
  exact ⟨fuel,equality_event dummy ctx memory execution.2 _ observed prior reached work progress computed factors equality⟩

/-- The equality-point case of the product ZeroCheck is charged to expected
specified work; no hash event is excluded. -/
theorem equalityCase_bound (coins : Measure Tape) (Memory : Type) (bundle : Bundle) (code : List Instruction)
    (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) :
    (coins.prod law) {execution | Case Memory bundle code publicData privateData dummy (EqualityEvent Memory dummy) execution} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData * (1/(2 : ENNReal)^240) := by
  have rate : FirstReadMissKernel.rate 4 8 ≤ 1/(2 : ENNReal)^240 := by
    unfold FirstReadMissKernel.rate
    rw [Nat.cast_ofNat]
    exact NativeGoldEqualityVectorLaw.production_rate
  exact (measure_mono (fun execution failed =>
    equalityCase_event Memory bundle code publicData privateData dummy execution failed)).trans
    ((FirstReadMissKernel.lifetime_bound (family bundle dummy)
      (NativeGoldRelationCandidates.family_size _ (ConstructedGoldPbsProductCandidates.candidates_size bundle dummy) 4 8)
      coins code publicData privateData dummy).trans (mul_le_mul' le_rfl rate))

/-- The previous residual is the equality-point case or the residual that
keeps only the hiding and tail events of the product ZeroCheck. -/
theorem residual_cases (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World)
    (failed : ConstructedGoldPbsProductResidual.Residual Memory bundle code publicData privateData dummy execution) :
    Case Memory bundle code publicData privateData dummy (EqualityEvent Memory dummy) execution ∨
      Residual Memory bundle code publicData privateData dummy (ZeroEvent Memory dummy) execution :=
  residual_split Memory bundle code publicData privateData dummy _ _ _
    (fun ctx world prior reached history factors failed => algebraic_cases ctx world prior reached history factors failed)
    execution (residual_algebraic Memory bundle code publicData privateData dummy execution failed)

/-- Wrong-output bound at the `2^128` scale with the equality-point event of
the product ZeroCheck charged: the new term is `expectedWork/2^112`. -/
theorem wrongOutput_work_128 (coins : Measure Tape) (Memory : Type) (bundle : Bundle)
    (code : List Instruction) (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) :
    (2 : ENNReal)^128 * (coins.prod law) {execution | WrongOutput Memory bundle code publicData privateData execution} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^8 +
        PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^112 +
        (PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^112 +
          (PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^107 +
            PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^31)) +
        (PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^112 +
          (2 : ENNReal)^128 * (coins.prod law)
            {execution | Residual Memory bundle code publicData privateData dummy (ZeroEvent Memory dummy) execution}) := by
  have scale : (2 : ENNReal)^128 * (1/(2 : ENNReal)^240) = (2^112 : ENNReal)⁻¹ := by
    rw [one_div,show (240 : ℕ) = 128+112 from rfl,pow_add,ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      ← mul_assoc,ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_mul]
  have cover : {execution | ConstructedGoldPbsProductResidual.Residual Memory bundle code publicData privateData dummy execution} ⊆
      {execution | Case Memory bundle code publicData privateData dummy (EqualityEvent Memory dummy) execution} ∪
        {execution | Residual Memory bundle code publicData privateData dummy (ZeroEvent Memory dummy) execution} :=
    fun execution failed => residual_cases Memory bundle code publicData privateData dummy execution failed
  have equality : (2 : ENNReal)^128 * (coins.prod law)
      {execution | Case Memory bundle code publicData privateData dummy (EqualityEvent Memory dummy) execution} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^112 := by
    calc
      _ ≤ (2 : ENNReal)^128 * (PrivateCoinByteWork.expectedWork coins code publicData privateData * (1/(2 : ENNReal)^240)) :=
        mul_le_mul' le_rfl (equalityCase_bound coins Memory bundle code publicData privateData dummy)
      _ = PrivateCoinByteWork.expectedWork coins code publicData privateData * ((2 : ENNReal)^128 * (1/(2 : ENNReal)^240)) := by ring
      _ = _ := by rw [scale,div_eq_mul_inv]
  apply (ConstructedGoldPbsProductResidual.wrongOutput_work_128 coins Memory bundle code publicData privateData dummy).trans
  apply add_le_add le_rfl
  apply (mul_le_mul' le_rfl ((measure_mono cover).trans (measure_union_le _ _))).trans
  rw [mul_add]
  exact add_le_add equality le_rfl

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsProductEqualityWork
