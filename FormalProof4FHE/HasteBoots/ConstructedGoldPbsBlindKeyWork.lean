module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindResidual
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindKeyBinding
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsCoverWork
@[expose] public section

/-! Wrong-output bound of the calibrated native Goldilocks PBS verifier with
the bootstrapping-key sub-residual charged to the machine-history hash event.

Added hypothesis, visible in the event: `BlindHonest`, in this execution every
accepted calibrated run observed in the machine history that is `Decoded` to
a reference (honest switching key, wrong output) also has its sixteen
bootstrapping-key roots honestly committed to that reference key in the same
world and history (`ConstructedGoldPbsBlindSetup.blindCommitted`). It is a
condition on all such runs of the execution, like `Budgeted`; an execution
that contains an accepted run with honest switching roots and other
bootstrapping roots is outside the event. A bound for the event "some run is
decoded with committed bootstrapping roots" would need the earlier case
splits restated with the same witness, which is not done here.

Claimed: `cases` and `wrongOutput_work_128` for the event
`Budgeted ∧ BlindHonest ∧ WrongOutput`, with the rates of
`ConstructedGoldPbsLookupWork.wrongOutput_work_128` (the key sub-residual is
the already charged hash event; no new term) and the residual `Residual`: the
same accepted decoded witness with one of the nine sub-residuals `Open`.

Not claimed: any bound for `Residual`; any bound outside `Budgeted` or
`BlindHonest`. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindKeyWork
open ConstructedGoldPbsLookupWork (Budgeted)
open ConstructedGoldPbsCoverWork (Covered)
open ConstructedGoldPbsBlindSetup (blindCommitted)
open ConstructedGoldPbsBlindSplit (Chain Tables tables WrongArithmetic WrongLinkage WrongMonomialTransform WrongMonomialProduct
  WrongDuplicate WrongCoefficientDigits WrongDigitTransform WrongKeyRows WrongProduct WrongResultTransform)
open ConstructedGoldPbsIncrementSplit (nttRoot)
open ConstructedGoldPbsExperiment (Run Reference)
open ConstructedGoldPbsSetupResidual (Decoded WrongOutput)
open ClassicalGoldRoleBundle (Bundle parameters)
open ConstructedGoldClassicalStandardEntry (Context program)
open ConstructedGoldClassicalKeySwitchEntry (Prefix)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work)
open NativeGoldRelationOpenings (Progress)
open NativeFields (Goldilocks)
open NativeRootMessage (Digest)
open InputIndexedOracle (Input World law)
open OracleProgram (run)
open PrivateCoinReplay (Tape)
open PrivateCoinByteMachine (Instruction)
open InterpreterScalarLifetime (privateProgram)
open MeasureTheory
noncomputable section

/-- Every decoded accepted calibrated run observed in the machine history, at
any horizon, has honestly committed bootstrapping-key roots for its reference key. -/
def BlindHonest (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (execution : Tape × World) : Prop :=
  ∀ fuel, ∀ witness : Run Memory bundle (privateProgram code publicData execution.1 privateData fuel) execution.2,
    ∀ reference, Decoded witness.ctx execution.2
        (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2 reference →
      blindCommitted (parameters witness.ctx.bundle .coefficients) (nttRoot witness.ctx.runtime.tables) execution.2
        (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2
        witness.ctx.binary.roots.val reference.key

/-- The nine sub-residuals of the blind-rotation chain other than the key rows. -/
def Open {Memory : Type} (psi : Goldilocks) (source : Tables) (ctx : Context Memory) : Prop :=
  WrongArithmetic source ∨ WrongLinkage source ctx ∨ WrongMonomialTransform psi source ∨
    WrongMonomialProduct psi source ctx ∨ WrongDuplicate source ∨ WrongCoefficientDigits source ∨
    WrongDigitTransform psi source ∨ WrongProduct source ∨ WrongResultTransform psi source

/-- A broken link is a wrong key row or one of the nine other sub-residuals. -/
theorem chain_cases {Memory : Type} (psi : Goldilocks) (source : Tables) (ctx : Context Memory) (reference : Reference)
    (broken : Chain psi source ctx reference) : WrongKeyRows psi source reference ∨ Open psi source ctx := by
  rcases broken with first | second | third | fourth | fifth | sixth | seventh | keys | ninth | tenth
  · exact Or.inr (Or.inl first)
  · exact Or.inr (Or.inr (Or.inl second))
  · exact Or.inr (Or.inr (Or.inr (Or.inl third)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl fourth))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl fifth)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl sixth))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl seventh)))))))
  · exact Or.inl keys
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ninth))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr tenth))))))))

/-- Everything not yet bounded: an accepted wrong-output witness under the
honest setup with a broken link other than the key rows, on the candidate
tables of its roots in the machine history. -/
def Residual (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World) : Prop :=
  ∃ fuel, ∃ witness : Run Memory bundle (privateProgram code publicData execution.1 privateData fuel) execution.2,
    ∃ reference, Decoded witness.ctx execution.2
        (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2 reference ∧
      ∃ (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
        (_ : (run (program witness.ctx witness.memory) execution.2).run.1 =
          .verification prior (.verification reached (.verification work (.done progress)))),
        Open (nttRoot witness.ctx.runtime.tables)
          (tables dummy execution.2 (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2 witness.ctx)
          witness.ctx

/-- Under `BlindHonest`, the split residual is the machine-history hash event or `Residual`. -/
theorem residual_cases (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World)
    (honest : BlindHonest Memory bundle code publicData privateData execution)
    (failed : ConstructedGoldPbsBlindResidual.Residual Memory bundle code publicData privateData dummy execution) :
    (∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution) ∨
      Residual Memory bundle code publicData privateData dummy execution := by
  obtain ⟨fuel,witness,reference,decoded,prior,reached,work,progress,computed,broken⟩ := failed
  have truthful := (OracleProgram.run_replay (privateProgram code publicData execution.1 privateData fuel)).truthful execution.2
  rcases chain_cases _ _ witness.ctx reference broken with keys | rest
  · exact Or.inl ⟨fuel,ConstructedGoldPbsBlindKeyBinding.wrongKeyRows_bad dummy witness.ctx witness.memory execution.2 prior reached
      work progress computed _ truthful witness.observed _ reference (honest fuel witness reference decoded) keys⟩
  · exact Or.inr ⟨fuel,witness,reference,decoded,prior,reached,work,progress,computed,rest⟩

/-- The event `Budgeted ∧ BlindHonest ∧ WrongOutput` is covered by the charged
events of `ConstructedGoldPbsLookupWork.cases` and `Residual`. -/
theorem cases (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) :
    Covered Memory bundle code publicData privateData dummy
      {execution | Budgeted Memory bundle code publicData privateData execution ∧
        BlindHonest Memory bundle code publicData privateData execution ∧
        WrongOutput Memory bundle code publicData privateData execution}
      {execution | Residual Memory bundle code publicData privateData dummy execution} := by
  intro execution failed
  rcases ConstructedGoldPbsLookupWork.cases Memory bundle code publicData privateData dummy execution failed.1 failed.2.2 with
    hash | openings | algebraic | charged | equality | batch | row | seed | challenge | helper | residual
  · exact Or.inl hash
  · exact Or.inr (Or.inl openings)
  · exact Or.inr (Or.inr (Or.inl algebraic))
  · exact Or.inr (Or.inr (Or.inr (Or.inl charged)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl equality))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl batch)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl row))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl seed)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl challenge))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl helper)))))))))
  · rcases residual_cases Memory bundle code publicData privateData dummy execution failed.2.1
        (ConstructedGoldPbsBlindResidual.residual_links Memory bundle code publicData privateData dummy execution residual) with
      hash | final
    · exact Or.inl hash
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr final)))))))))

/-- The bound of `ConstructedGoldPbsLookupWork.wrongOutput_work_128` for
budgeted executions with honest bootstrapping-key roots, with the residual
reduced to the nine sub-residuals `Open`. -/
theorem wrongOutput_work_128 (coins : Measure Tape) (Memory : Type) (bundle : Bundle)
    (code : List Instruction) (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) :
    (2 : ENNReal)^128 * (coins.prod law) {execution | Budgeted Memory bundle code publicData privateData execution ∧
        BlindHonest Memory bundle code publicData privateData execution ∧
        WrongOutput Memory bundle code publicData privateData execution} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^8 +
        PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^112 +
        (PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^112 +
          (PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^107 +
            PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^31)) +
        (PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^112 +
          (PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^112 +
            PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^107)) +
        (PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^110 +
          PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^127 +
          (9/4096 : ENNReal) * PrivateCoinByteWork.expectedWork coins code publicData privateData) +
        PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^116 +
        PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^112 +
        PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^31 +
        (PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^3 + PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^56) +
        PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^8 +
        (2 : ENNReal)^128 * (coins.prod law)
          {execution | Residual Memory bundle code publicData privateData dummy execution} :=
  ConstructedGoldPbsCoverWork.work_128 coins Memory bundle code publicData privateData dummy _ _
    (cases Memory bundle code publicData privateData dummy)

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindKeyWork
