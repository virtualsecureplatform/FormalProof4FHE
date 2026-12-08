module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsForged
@[expose] public section

/-! Witness-preserving case split of the calibrated native Goldilocks PBS
verifier.

For one fixed horizon, accepted run, reference and acceptance trace, the
case chain of `ConstructedGoldPbsSetupResidual` through
`ConstructedGoldPbsBlindKeyWork` is restated so that the conclusion is a
charged execution-level event (`Charges`, the disjunction of
`ConstructedGoldPbsCoverWork.Covered`) or the residual predicate of that same
run. The charged events remain existential over horizons and runs. The proofs
apply the per-run deterministic splits directly; the existential `cases`
lemmas of the earlier modules are not used.

Claimed: `source_step` (decoded accepted run: charged, wrong accumulator, or
wrong coefficient digits), `radix_step` (wrong coefficient digits: charged or
failed comparison lookup), `lookup_step` (failed lookup of a run with
`switchingRepetitions ≤ 2^14`: charged), `blind_step` (wrong accumulator of a
run with committed bootstrapping roots: charged or `Open`), and `local_cases`
(a run with `Setup`: charged or `Open` for that run).

Not claimed: any probability bound; any statement about other accepted runs
of the execution. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsForgedCases
open ConstructedGoldPbsForged (Setup)
open ConstructedGoldPbsBlindKeyWork (Open chain_cases)
open ConstructedGoldPbsBlindSetup (blindCommitted)
open ConstructedGoldPbsBlindSplit (tables)
open ConstructedGoldPbsLookupWork (ChallengeCase HelperCase)
open ConstructedGoldPbsRadixWork (Charged)
open ClassicalGoldRoleBundle (roleIndex parameters)
open ConstructedGoldPbsRadixSplit (WrongLookup)
open ConstructedGoldPbsInputOpening (InputCase)
open ConstructedGoldPbsLinearOpening (LinearCase)
open ConstructedGoldPbsExperiment (Run Accepted Reference)
open ConstructedGoldPbsSetupResidual (Decoded)
open ConstructedGoldPbsStageSplit (BlindResidual)
open ConstructedGoldPbsAmbientSplit (View candidate)
open ConstructedGoldPbsIncrementSplit (nttRoot Factors WrongDigits WrongTransform)
open ConstructedGoldPbsNttSplit (WrongCoefficientDigits)
open ConstructedGoldPbsNttOpenings (BatchCase)
open ConstructedGoldPbsNttWork (RowCase)
open ConstructedGoldPbsProductEqualityWork (EqualityEvent Case)
open ConstructedGoldPbsOpeningWork (OpeningCase)
open ConstructedGoldPbsProductOpeningWork (ProductCase)
open ConstructedGoldPbsAlgebraicWork (AlgebraicCase)
open ConstructedGoldClassicalExtractionSourceOutput (radius)
open NativeGoldKeySwitchTableDecoder (decodeTables)
open ClassicalGoldRoleBundle (Bundle)
open ConstructedGoldClassicalStandardEntry (Context program original)
open ConstructedGoldClassicalKeySwitchEntry (Prefix nativeContext)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work)
open NativeGoldRelationOpenings (Progress)
open NativeGoldPcsWorkers (Prepared)
open NativeRootMessage (Digest)
open InputIndexedOracle (Input World)
open OracleProgram (run)
open PrivateCoinReplay (Tape)
open PrivateCoinByteMachine (Instruction)
open InterpreterScalarLifetime (privateProgram)
noncomputable section

/-- A charged event of `ConstructedGoldPbsCoverWork.Covered` for `execution`, or `rest`. -/
def Charges (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World) (rest : Prop) : Prop :=
  (∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution) ∨
    ((OpeningCase Memory bundle code publicData privateData dummy execution ∨
        ProductCase Memory bundle code publicData privateData dummy execution ∨
        InputCase Memory bundle code publicData privateData dummy execution ∨
        LinearCase Memory bundle code publicData privateData dummy execution) ∧
      ¬∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution) ∨
    AlgebraicCase Memory bundle decodeTables code publicData privateData dummy execution ∨
    (∃ fuel, Charged Memory bundle dummy (privateProgram code publicData execution.1 privateData fuel) execution.2) ∨
    Case Memory bundle code publicData privateData dummy (EqualityEvent Memory dummy) execution ∨
    PrivateCoinByteAnyProfile.Failure Memory code publicData privateData dummy
      (ClassicalGoldRoleBundle.target bundle (roleIndex .finalCoefficients)) execution ∨
    RowCase bundle code publicData privateData dummy execution ∨
    (∃ fuel, PrivateCoinSeedOrderProbability.Bad code publicData privateData fuel execution) ∨
    ChallengeCase code publicData privateData dummy execution ∨
    HelperCase Memory bundle code publicData privateData dummy execution ∨
    rest

section Constructors
variable {Memory : Type} {bundle : Bundle} {code : List Instruction} {publicData : Input}
  {privateData : ClosedByteMachine.Tape → Input} {dummy : Digest} {execution : Tape × World} {rest : Prop}

theorem Charges.root (fuel : ℕ) (bad : PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution) :
    Charges Memory bundle code publicData privateData dummy execution rest :=
  Or.inl ⟨fuel,bad⟩

/-- A single-opening case is the hash event or the opening case outside it. -/
theorem Charges.opening
    (failed : OpeningCase Memory bundle code publicData privateData dummy execution ∨
      ProductCase Memory bundle code publicData privateData dummy execution ∨
      InputCase Memory bundle code publicData privateData dummy execution ∨
      LinearCase Memory bundle code publicData privateData dummy execution) :
    Charges Memory bundle code publicData privateData dummy execution rest := by
  classical
  by_cases root : ∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution
  · exact Or.inl root
  · exact Or.inr (Or.inl ⟨failed,root⟩)

theorem Charges.algebraic (failed : AlgebraicCase Memory bundle decodeTables code publicData privateData dummy execution) :
    Charges Memory bundle code publicData privateData dummy execution rest :=
  Or.inr (Or.inr (Or.inl failed))

theorem Charges.charged (fuel : ℕ)
    (occurred : Charged Memory bundle dummy (privateProgram code publicData execution.1 privateData fuel) execution.2) :
    Charges Memory bundle code publicData privateData dummy execution rest :=
  Or.inr (Or.inr (Or.inr (Or.inl ⟨fuel,occurred⟩)))

theorem Charges.equality (failed : Case Memory bundle code publicData privateData dummy (EqualityEvent Memory dummy) execution) :
    Charges Memory bundle code publicData privateData dummy execution rest :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl failed))))

theorem Charges.batch (failed : BatchCase Memory bundle code publicData privateData dummy execution) :
    Charges Memory bundle code publicData privateData dummy execution rest :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    (ConstructedGoldPbsNttOpenings.batchCase_failure Memory bundle code publicData privateData dummy execution failed))))))

theorem Charges.row (failed : RowCase bundle code publicData privateData dummy execution) :
    Charges Memory bundle code publicData privateData dummy execution rest :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl failed))))))

theorem Charges.remaining (left : rest) : Charges Memory bundle code publicData privateData dummy execution rest :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr left)))))))))

/-- The remaining case may be split further. -/
theorem Charges.bind {other : Prop} (first : Charges Memory bundle code publicData privateData dummy execution rest)
    (next : rest → Charges Memory bundle code publicData privateData dummy execution other) :
    Charges Memory bundle code publicData privateData dummy execution other := by
  rcases first with hash | openings | algebraic | charged | equality | batch | row | seed | challenge | helper | remaining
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
  · exact next remaining

end Constructors

/-- A wrong digit source or result transform of the key-product factors of
one accepted run is a charged event or a wrong coefficient digit source of
that run (`ConstructedGoldPbsNttSplit.increment_split`). -/
theorem ntt_step (Memory : Type) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World) (fuel : ℕ)
    (ctx : Context Memory) (memory : Memory) (accepted : Accepted ctx memory execution.2)
    (observed : (run (program ctx memory) execution.2).run.2.Sublist
      (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2)
    (primitive : IsPrimitiveRoot (nttRoot ctx.runtime.tables) (2^(10+1)))
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) execution.2).run.1 =
      .verification prior (.verification reached (.verification work (.done progress))))
    {prepared : Prepared}
    (view : View dummy (original ctx) execution.2 prior reached work prepared
      (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2)
    (factors : Factors dummy (original ctx) execution.2 prior reached
      (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2)
    (size : 2^work.claim.query.length*
      ((ConstructedGoldClassicalExtractionObligations.nativeContext (original ctx) prior reached).input.parameters 0).width.val = 2*1024)
    (wrong : WrongDigits (nttRoot ctx.runtime.tables) (ConstructedGoldPbsExperiment.claimedAccumulator ctx false) factors ∨
      WrongTransform (nttRoot ctx.runtime.tables) factors
        (NativeGoldExtractionCandidateCipher.increment
          (ConstructedGoldClassicalExtractionObligations.nativeContext (original ctx) prior reached) work size
          (candidate dummy (original ctx) memory execution.2 prior reached work progress computed view radius))) :
    Charges Memory ctx.bundle code publicData privateData dummy execution
      (WrongCoefficientDigits ctx.bundle dummy execution.2
        (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2
        (nativeContext (original ctx) prior).front.input.proof.coefficients.val
        (ConstructedGoldPbsExperiment.claimedAccumulator ctx false)) := by
  rcases ConstructedGoldPbsNttSplit.increment_split dummy ctx memory execution.2
      (privateProgram code publicData execution.1 privateData fuel) observed prior reached work progress computed primitive
      view factors size (ConstructedGoldPbsExperiment.claimedAccumulator ctx false) wrong with
    ⟨slot,link,receipt,member,batch⟩ | row | (hazard | coverage | collision) | digits
  · exact Charges.batch ⟨fuel,⟨ctx,rfl,memory,accepted,observed⟩,prior,reached,work,progress,computed,slot,link,receipt,member,batch⟩
  · exact Charges.row ⟨fuel,row⟩
  · exact Charges.charged fuel (Or.inr (Or.inr (Or.inl hazard)))
  · exact Charges.charged fuel (ConstructedGoldPbsRadixWork.other_charged Memory ctx.bundle dummy _ execution.2
      (Or.inr (Or.inr (Or.inl coverage))))
  · exact Charges.charged fuel (ConstructedGoldPbsRadixWork.other_charged Memory ctx.bundle dummy _ execution.2
      (Or.inr (Or.inr (Or.inr collision))))
  · exact Charges.remaining digits

/-- A decoded accepted run with a fixed acceptance trace is a charged event,
has a wrong claimed accumulator, or has a wrong coefficient digit source. -/
theorem source_step (Memory : Type) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World) (fuel : ℕ)
    (ctx : Context Memory) (memory : Memory) (accepted : Accepted ctx memory execution.2)
    (observed : (run (program ctx memory) execution.2).run.2.Sublist
      (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2)
    (reference : Reference)
    (decoded : Decoded ctx execution.2 (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2 reference)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) execution.2).run.1 =
      .verification prior (.verification reached (.verification work (.done progress)))) :
    Charges Memory ctx.bundle code publicData privateData dummy execution
      (BlindResidual ctx reference ∨
        WrongCoefficientDigits ctx.bundle dummy execution.2
          (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2
          (nativeContext (original ctx) prior).front.input.proof.coefficients.val
          (ConstructedGoldPbsExperiment.claimedAccumulator ctx false)) := by
  have truthful := (OracleProgram.run_replay (privateProgram code publicData execution.1 privateData fuel)).truthful execution.2
  rcases ConstructedGoldPbsAmbientSplit.split dummy ctx memory execution.2 _ truthful observed
      prior reached work progress computed reference decoded.2.2 with
    bad | blind | unframed | ⟨prepared,view,selected,increment | algebraic | opening⟩
  · exact Charges.root fuel bad
  · exact Charges.remaining (Or.inl blind)
  · exact (unframed (ConstructedGoldClassicalExtractionZeroFrames.standard_single ctx memory execution.2
      prior reached work progress computed)).elim
  · rcases ConstructedGoldPbsIncrementSplit.split dummy ctx memory execution.2 _ truthful observed
        prior reached work progress computed view reference increment with
      bad | unframed | root | ⟨factors,size,keys | digits | product | transform⟩
    · exact Charges.root fuel bad
    · exact (ConstructedGoldPbsProductFrames.standard ctx memory execution.2 prior reached work progress computed unframed).elim
    · exact (root decoded.1).elim
    · exact Charges.root fuel (ConstructedGoldPbsKeyBinding.wrongKeyRows_bad dummy ctx memory execution.2 _ truthful
        prior reached work progress computed factors _ reference.key decoded.2.1.2.2 keys)
    · exact (ntt_step Memory code publicData privateData dummy execution fuel ctx memory accepted observed decoded.1
        prior reached work progress computed view factors size (Or.inl digits)).bind (fun wrong => Charges.remaining (Or.inr wrong))
    · rcases ConstructedGoldPbsProductExposure.standard ctx memory execution.2 prior reached work progress
          computed factors product with ⟨slot,error⟩ | zero
      · exact Charges.opening (Or.inr (Or.inl
          ⟨fuel,⟨ctx,rfl,memory,accepted,observed⟩,prior,reached,work,progress,computed,slot.val,factors slot,error⟩))
      · rcases ConstructedGoldPbsProductEqualityWork.algebraic_cases ctx execution.2 prior reached _ factors zero with
          equality | hidden
        · exact Charges.equality ⟨fuel,⟨ctx,rfl,memory,accepted,observed⟩,prior,reached,work,progress,computed,factors,equality⟩
        · obtain ⟨later,charged⟩ := ConstructedGoldPbsProductWork.zero_event Memory ctx.bundle code publicData privateData dummy
            execution (Or.inr ⟨fuel,⟨ctx,rfl,memory,accepted,observed⟩,prior,reached,work,progress,computed,factors,hidden⟩)
          exact Charges.charged later (Or.inr (Or.inr (Or.inr charged)))
    · exact (ntt_step Memory code publicData privateData dummy execution fuel ctx memory accepted observed decoded.1
        prior reached work progress computed view factors size (Or.inr transform)).bind (fun wrong => Charges.remaining (Or.inr wrong))
  · rcases ConstructedGoldPbsAlgebraicExposure.algebraic_cases dummy ctx memory execution.2 prior reached work
        progress computed view algebraic with equality | hidden | tail
    · exact Charges.algebraic ⟨fuel,⟨ctx,rfl,memory,accepted,observed⟩,prior,reached,work,progress,computed,prepared,view,equality,
        ConstructedGoldPbsSourceMention.standard dummy ctx memory execution.2 prior reached work progress computed view,
        ConstructedGoldPbsTableDecoder.standard ctx memory execution.2 prior reached work progress computed⟩
    · obtain ⟨later,charged⟩ := ConstructedGoldPbsProductWork.zero_event Memory ctx.bundle code publicData privateData dummy
        execution (Or.inl (Or.inl ⟨fuel,⟨ctx,rfl,memory,accepted,observed⟩,prior,reached,work,progress,computed,prepared,view,hidden⟩))
      exact Charges.charged later (Or.inr (Or.inr (Or.inr charged)))
    · obtain ⟨later,charged⟩ := ConstructedGoldPbsProductWork.zero_event Memory ctx.bundle code publicData privateData dummy
        execution (Or.inl (Or.inr ⟨fuel,⟨ctx,rfl,memory,accepted,observed⟩,prior,reached,work,progress,computed,prepared,view,tail⟩))
      exact Charges.charged later (Or.inr (Or.inr (Or.inr charged)))
  · exact Charges.opening (Or.inl ⟨fuel,⟨ctx,rfl,memory,accepted,observed⟩,prior,reached,work,progress,computed,prepared,view,opening⟩)

/-- A wrong coefficient digit source of one accepted run is a charged event
or a failed comparison lookup of that run. -/
theorem radix_step (Memory : Type) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World) (fuel : ℕ)
    (ctx : Context Memory) (memory : Memory) (accepted : Accepted ctx memory execution.2)
    (observed : (run (program ctx memory) execution.2).run.2.Sublist
      (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) execution.2).run.1 =
      .verification prior (.verification reached (.verification work (.done progress))))
    (digits : WrongCoefficientDigits ctx.bundle dummy execution.2
      (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2
      (nativeContext (original ctx) prior).front.input.proof.coefficients.val
      (ConstructedGoldPbsExperiment.claimedAccumulator ctx false)) :
    Charges Memory ctx.bundle code publicData privateData dummy execution
      (WrongLookup ctx.bundle dummy execution.2
        (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2
        (nativeContext (original ctx) prior).front.input.proof.coefficients.val
        (nativeContext (original ctx) prior).front.input.proof.decomposition.borrowRoots.val) := by
  rcases ConstructedGoldPbsRadixSplit.split ctx.bundle dummy execution.2 _
      (nativeContext (original ctx) prior).front.input.proof.input _
      (nativeContext (original ctx) prior).front.input.proof.decomposition.borrowRoots.val _ digits with input | linear | lookup
  · rcases ConstructedGoldPbsInputSplit.input_split dummy ctx memory execution.2
        (privateProgram code publicData execution.1 privateData fuel) observed prior reached work progress computed input with
      bad | ⟨known,error⟩ | hazard | coverage | collision
    · exact Charges.root fuel bad
    · exact Charges.opening (Or.inr (Or.inr (Or.inl
        ⟨fuel,⟨ctx,rfl,memory,accepted,observed⟩,prior,reached,work,progress,computed,known,error⟩)))
    · exact Charges.charged fuel (Or.inr (Or.inl hazard))
    · exact Charges.charged fuel (ConstructedGoldPbsRadixWork.other_charged Memory ctx.bundle dummy _ execution.2
        (Or.inr (Or.inr (Or.inl coverage))))
    · exact Charges.charged fuel (ConstructedGoldPbsRadixWork.other_charged Memory ctx.bundle dummy _ execution.2
        (Or.inr (Or.inr (Or.inr collision))))
  · rcases ConstructedGoldPbsLinearSplit.linear_split dummy ctx memory execution.2
        (privateProgram code publicData execution.1 privateData fuel) observed prior reached work progress computed linear with
      bad | ⟨slot,opened,error⟩ | hazard | other
    · exact Charges.root fuel bad
    · exact Charges.opening (Or.inr (Or.inr (Or.inr
        ⟨fuel,⟨ctx,rfl,memory,accepted,observed⟩,prior,reached,work,progress,computed,slot,opened,error⟩)))
    · exact Charges.charged fuel (Or.inl hazard)
    · exact Charges.charged fuel (ConstructedGoldPbsRadixWork.other_charged Memory ctx.bundle dummy _ execution.2 other)
  · exact Charges.remaining lookup

/-- A failed comparison lookup of one accepted run with
`switchingRepetitions ≤ 2^14` is a charged event. -/
theorem lookup_step (Memory : Type) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World) (fuel : ℕ)
    (ctx : Context Memory) (memory : Memory)
    (observed : (run (program ctx memory) execution.2).run.2.Sublist
      (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2)
    (small : ctx.switchingRepetitions.val ≤ 2^14)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) execution.2).run.1 =
      .verification prior (.verification reached (.verification work (.done progress))))
    (lookup : WrongLookup ctx.bundle dummy execution.2
      (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2
      (nativeContext (original ctx) prior).front.input.proof.coefficients.val
      (nativeContext (original ctx) prior).front.input.proof.decomposition.borrowRoots.val) :
    Charges Memory ctx.bundle code publicData privateData dummy execution False := by
  classical
  have domain := ConstructedGoldPbsLookupProofDomain.standard ctx memory execution.2 prior reached work progress computed small
  obtain ⟨roots,caller,index,bad⟩ := ConstructedGoldPbsLookupFailure.rebuilt_nonmember ctx memory execution.2 prior reached work
    progress computed (privateProgram code publicData execution.1 privateData fuel) observed domain dummy lookup
  have family : ConstructedGoldPbsLookupFamily.Failure Memory ctx.bundle code publicData privateData dummy execution :=
    ⟨roots,_,fuel,caller,index,bad⟩
  by_cases root : ∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution
  · exact Or.inl root
  by_cases other : ∃ fuel, GlobalReferenceBad.OtherBad (privateProgram code publicData execution.1 privateData fuel) execution.2
  · obtain ⟨later,occurred⟩ := other
    exact Charges.charged later (ConstructedGoldPbsRadixWork.other_charged Memory ctx.bundle dummy _ execution.2 occurred)
  rcases ConstructedGoldPbsLookupFamily.covered Memory ctx.bundle code publicData privateData dummy execution family with
    hash | reference | seed | challenge | helper | batch
  · exact (root hash).elim
  · exact (other reference).elim
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl seed)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨challenge,fun ⟨later,occurred⟩ =>
      occurred.elim (fun hash => root ⟨later,hash⟩) (fun reference => other ⟨later,reference⟩)⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨helper,root⟩)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl batch)))))

/-- A wrong claimed accumulator of one decoded accepted run with committed
bootstrapping-key roots is the hash event or one of the nine sub-residuals
`Open` of that run. -/
theorem blind_step (Memory : Type) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World) (fuel : ℕ)
    (ctx : Context Memory) (memory : Memory)
    (observed : (run (program ctx memory) execution.2).run.2.Sublist
      (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2)
    (reference : Reference)
    (decoded : Decoded ctx execution.2 (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2 reference)
    (committed : blindCommitted (parameters ctx.bundle .coefficients) (nttRoot ctx.runtime.tables) execution.2
      (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2 ctx.binary.roots.val reference.key)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) execution.2).run.1 =
      .verification prior (.verification reached (.verification work (.done progress))))
    (blind : BlindResidual ctx reference) :
    Charges Memory ctx.bundle code publicData privateData dummy execution
      (Open (nttRoot ctx.runtime.tables)
        (tables dummy execution.2 (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2 ctx) ctx) := by
  have truthful := (OracleProgram.run_replay (privateProgram code publicData execution.1 privateData fuel)).truthful execution.2
  rcases chain_cases _ _ ctx reference
      (ConstructedGoldPbsBlindFrontend.chain dummy
        (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2 ctx memory execution.2 prior _
        computed reference decoded.2.1.1 decoded.2.1.2.1 decoded.1 blind) with keys | rest
  · exact Charges.root fuel (ConstructedGoldPbsBlindKeyBinding.wrongKeyRows_bad dummy ctx memory execution.2 prior reached
      work progress computed _ truthful observed _ reference committed keys)
  · exact Charges.remaining rest

/-- For one horizon, one accepted run with `Setup` for one reference, and
one acceptance trace of that run: a charged event of the execution, or one of
the nine sub-residuals `Open` of that same run. -/
theorem local_cases (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World) (fuel : ℕ)
    (witness : Run Memory bundle (privateProgram code publicData execution.1 privateData fuel) execution.2)
    (reference : Reference)
    (setup : Setup witness.ctx execution.2
      (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2 reference)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program witness.ctx witness.memory) execution.2).run.1 =
      .verification prior (.verification reached (.verification work (.done progress)))) :
    Charges Memory bundle code publicData privateData dummy execution
      (Open (nttRoot witness.ctx.runtime.tables)
        (tables dummy execution.2 (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2 witness.ctx)
        witness.ctx) := by
  obtain ⟨ctx,calibrated,memory,accepted,observed⟩ := witness
  subst calibrated
  obtain ⟨decoded,small,committed⟩ := setup
  refine (source_step Memory code publicData privateData dummy execution fuel ctx memory accepted observed reference decoded
    prior reached work progress computed).bind ?_
  rintro (blind | digits)
  · exact blind_step Memory code publicData privateData dummy execution fuel ctx memory observed reference decoded committed
      prior reached work progress computed blind
  · exact (radix_step Memory code publicData privateData dummy execution fuel ctx memory accepted observed
      prior reached work progress computed digits).bind (fun lookup =>
        (lookup_step Memory code publicData privateData dummy execution fuel ctx memory observed small
          prior reached work progress computed lookup).bind False.elim)

/-- A blind-rotation link failure on the very run that witnesses forgery. -/
def ForgedResidual {limit : optParam (Option ℕ) none} (Memory : Type) (bundle : Bundle) (code : List Instruction)
    (publicData : Input) (privateData : ClosedByteMachine.Tape → Input)
    (dummy : Digest) (execution : Tape × World) : Prop :=
  ∃ fuel, ∃ witness : Run Memory bundle (privateProgram code publicData execution.1 privateData fuel) execution.2,
    ∃ reference, ConstructedGoldPbsForged.SetupWithin limit witness.ctx execution.2
      (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2 reference ∧
      Open (nttRoot witness.ctx.runtime.tables)
        (tables dummy execution.2 (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2 witness.ctx)
        witness.ctx

theorem forged_covered {limit : optParam (Option ℕ) none} (Memory : Type) (bundle : Bundle) (code : List Instruction)
    (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) :
    ConstructedGoldPbsCoverWork.Covered Memory bundle code publicData privateData dummy
      {execution | ConstructedGoldPbsForged.ForgedWithin limit Memory bundle code publicData privateData execution}
      {execution | ForgedResidual (limit := limit) Memory bundle code publicData privateData dummy execution} := by
  rintro execution ⟨fuel,witness,reference,setup⟩
  obtain ⟨prior,reached,work,progress,computed⟩ := witness.accepted
  exact (local_cases Memory bundle code publicData privateData dummy execution fuel witness reference
    setup.setup prior reached work progress computed).bind fun failed =>
      Charges.remaining ⟨fuel,witness,reference,setup,failed⟩

open MeasureTheory
open InputIndexedOracle (law)

/-- Partial expected-work bound with setup and link failure on the forging run. -/
theorem forged_work_128 {limit : optParam (Option ℕ) none} (coins : Measure Tape) (Memory : Type) (bundle : Bundle)
    (code : List Instruction) (publicData : Input) (privateData : ClosedByteMachine.Tape → Input)
    (dummy : Digest) :
    let W := PrivateCoinByteWork.expectedWork coins code publicData privateData
    (2 : ENNReal)^128 * (coins.prod law) {execution | ConstructedGoldPbsForged.ForgedWithin limit Memory bundle code publicData privateData execution} ≤
      W / 2^8 +
        W / 2^112 +
        (W / 2^112 +
          (W / 2^107 +
            W / 2^31)) +
        (W / 2^112 +
          (W / 2^112 +
            W / 2^107)) +
        (W / 2^110 +
          W / 2^127 +
          (9/4096 : ENNReal) * W) +
        W / 2^116 +
        W / 2^112 +
        W / 2^31 +
        (W / 2^3 + W / 2^56) +
        W / 2^8 +
        (2 : ENNReal)^128 * (coins.prod law)
          {execution | ForgedResidual (limit := limit) Memory bundle code publicData privateData dummy execution} :=
  ConstructedGoldPbsCoverWork.work_128 coins Memory bundle code publicData privateData dummy _ _
    (forged_covered (limit := limit) Memory bundle code publicData privateData dummy)

/-- The charged events use at most 139/1024 of the scaled work budget. -/
theorem forged_work_budget {limit : optParam (Option ℕ) none} (coins : Measure Tape) (Memory : Type) (bundle : Bundle)
    (code : List Instruction) (publicData : Input) (privateData : ClosedByteMachine.Tape → Input)
    (dummy : Digest) :
    let W := PrivateCoinByteWork.expectedWork coins code publicData privateData
    (2 : ENNReal)^128 * (coins.prod law)
        {execution | ConstructedGoldPbsForged.ForgedWithin limit Memory bundle code publicData privateData execution} ≤
      (139/1024 : ENNReal) * W + (2 : ENNReal)^128 * (coins.prod law)
        {execution | ForgedResidual (limit := limit) Memory bundle code publicData privateData dummy execution} := by
  intro W
  apply (forged_work_128 (limit := limit) coins Memory bundle code publicData privateData dummy).trans
  apply add_le_add_left
  change _ ≤ (139/1024 : ENNReal) * W
  dsimp only [W]
  simp only [div_eq_mul_inv, mul_comm (PrivateCoinByteWork.expectedWork coins code publicData privateData), ← add_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  norm_num


end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsForgedCases
