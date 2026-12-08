module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindRadixTables
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindRadixLookup
open ConstructedGoldClassicalStandardEntry (original program)
open ConstructedGoldPbsBlindRadixRoots (word)
open ClassicalGoldRoleBundle (parameters)
open NativeGoldRadixProgram (lookupContext)
open OracleProgram (run)
noncomputable section

def runtime {M : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context M) :=
  (ConstructedGoldClassicalRadixEntry.loopInput (original ctx).monomial.accumulator.radix).runtime

def Lookup {M : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context M) (world : InputIndexedOracle.World)
    (dummy : NativeRootMessage.Digest) (history : List NativeTranscript.Observation) (r : NativeGoldPbsRadixLoop.Receipt M) : Prop :=
  let c := lookupContext (r.call.context (runtime ctx) r.before) r.reached
  ∃ data : OriginalGoldLookupInitial.Job ctx.bundle .coefficients .helper (Or.inl rfl) c world r.completed.prepared.body,
    (data.origin.ready.jobs.get data.index).tag.repetition = 0 ∧ OriginalGoldLookupMembership.Nonmember data dummy history

def Linear {M : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context M) (world : InputIndexedOracle.World)
    (dummy : NativeRootMessage.Digest) (history : List NativeTranscript.Observation) (r : NativeGoldPbsRadixLoop.Receipt M) : Prop :=
  let c := r.call.context (runtime ctx) r.before
  ∃ spec : NativeGoldRadixLayout.Spec c r.reached, ¬DecompositionLinear.Relation (NativeGoldPbsDigits.radix c.input.config.bits : NativeFields.Goldilocks)
    (OriginalGoldLinearCompression.tables ctx.bundle .coefficients c world r.reached spec dummy history)

theorem cases {M : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context M) (memory : M) (world : InputIndexedOracle.World)
    (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix M) (reached : NativeGoldKeySwitchProgram.Reached M)
    (work : NativeGoldKeySwitchExtraction.Work) (progress : NativeGoldRelationOpenings.Progress M)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    (dummy : NativeRootMessage.Digest) (history : List NativeTranscript.Observation)
    (wrong : ConstructedGoldPbsBlindSplit.WrongCoefficientDigits (ConstructedGoldPbsBlindSplit.tables dummy world history ctx)) :
    ∃ r ∈ prior.prior.radix.receipts,
      Linear ctx world dummy history r ∨
        Lookup ctx world dummy history r := by
  obtain ⟨r,mem,pos,active,linear | ⟨limb,bad⟩⟩ := ConstructedGoldPbsBlindRadixRoots.native_failure
    ctx memory world prior reached _ computed dummy history wrong
  · have spec := ((NativeGoldRadixLayout.initialized_standard ctx memory world prior reached work progress computed).1 r mem).1
    obtain ⟨_,bits,full,count,_⟩ := ConstructedGoldPbsBlindRadixRoots.layout ctx memory world prior reached _ computed r mem
    exact ⟨r,mem,Or.inl ⟨spec,ConstructedGoldPbsBlindRadixTables.linear_failure ctx.bundle world r (runtime ctx) dummy history
      count bits full pos active linear spec⟩⟩
  refine ⟨r,mem,Or.inr ?_⟩
  let radix := (original ctx).monomial.accumulator.radix
  let c := r.call.context (runtime ctx) r.before
  have key := ConstructedGoldClassicalKeySwitchEntry.program_origin (original ctx) memory world prior _ computed
  have mono := ConstructedGoldClassicalMonomialEntry.program_origin (original ctx).monomial memory world prior.prior prior.context _ key.1
  have acc := ConstructedGoldClassicalAccumulatorEntry.program_origin (original ctx).monomial.accumulator memory world prior.prior.prior
    prior.prior.shape prior.prior.ntt prior.prior.radix prior.prior.built _ mono.1
  have checked := (ConstructedGoldClassicalRadixEntry.initialized radix memory world prior.prior.prior prior.prior.shape prior.prior.ntt
    prior.prior.radix acc.1).2.2.2.2 r mem
  have pars := ConstructedGoldClassicalRadixEntry.initialized_sources radix memory world prior.prior.prior prior.prior.shape prior.prior.ntt
    prior.prior.radix acc.1 r mem
  have helper : (lookupContext c r.reached).helper = parameters ctx.bundle .helper := pars.2.2.1
  have runAt := NativeGoldRadixProgram.program_origin c ctx.single ctx.batch r.memory world r.reached r.lookup checked.2.1
  have phase : r.lookup.phase = .batches r.completed.prepared r.completed.sources (.verification (.done r.completed.batches)) := by
    have done := checked.2.2
    unfold NativeGoldRadixProgram.completion at done
    split at done
    · rename_i prepared sources batches at_phase
      rw [← Option.some.inj done]
      exact at_phase
    · cases done
  let origin := OriginalGoldLookupScalarTerminals.origin (lookupContext c r.reached) ctx.single ctx.batch
    r.reached.linear.memory world r.completed.prepared r.completed.sources r.completed.batches (by rw [runAt.2.2.2.2.2]; exact phase)
  have roles := (ConstructedGoldClassicalLookupSourceRoles.initialized_standard ctx memory world prior reached work progress computed).1 r mem
  have covered := (NativeGoldRadixComparisonOrigin.initialized_standard ctx memory world prior reached work progress computed).1 r mem
  have spec := ((NativeGoldRadixLayout.initialized_standard ctx memory world prior reached work progress computed).1 r mem).1
  obtain ⟨_,bits,full,count,_⟩ := ConstructedGoldPbsBlindRadixRoots.layout ctx memory world prior reached _ computed r mem
  obtain ⟨index,job,repetition,failed⟩ := ConstructedGoldPbsBlindRadixTables.nonmember ctx.bundle world r (runtime ctx) dummy history
    count bits full pos active limb bad spec origin roles helper covered
  exact ⟨⟨origin,roles,helper,index,job⟩,repetition,failed⟩

open MeasureTheory
open PrivateCoinReplay (Tape)
open PrivateCoinByteMachine (Instruction)
open InputIndexedOracle (World Input law)
open InterpreterScalarLifetime (privateProgram)
open ClassicalGoldRoleBundle (Bundle)
open NativeRootMessage (Digest)

def Residual {limit : optParam (Option ℕ) none} (M : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (e : Tape × World) : Prop :=
  ∃ fuel, ∃ w : ConstructedGoldPbsExperiment.Run M bundle (privateProgram code publicData e.1 privateData fuel) e.2,
    let history := (run (privateProgram code publicData e.1 privateData fuel) e.2).run.2
    ∃ reference, ConstructedGoldPbsForged.SetupWithin limit w.ctx e.2 history reference ∧
      ∃ prior reached work progress, (run (program w.ctx w.memory) e.2).run.1 = .verification prior (.verification reached (.verification work (.done progress))) ∧
        ∃ r ∈ prior.prior.radix.receipts, Linear w.ctx e.2 dummy history r ∨ Lookup w.ctx e.2 dummy history r

theorem forged_work_budget {limit : optParam (Option ℕ) none} (coins : Measure Tape) (M : Type) (bundle : Bundle) (code : List Instruction)
    (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) :
    let W := PrivateCoinByteWork.expectedWork coins code publicData privateData
    (2 : ENNReal)^128 * (coins.prod law) {e | ConstructedGoldPbsForged.ForgedWithin limit M bundle code publicData privateData e} ≤
      (166/1024 : ENNReal)*W + (2 : ENNReal)^128 * (coins.prod law) {e | Residual (limit := limit) M bundle code publicData privateData dummy e} := by
  intro W
  apply (ConstructedGoldPbsDigitWork.forged_work_budget (limit := limit) coins M bundle code publicData privateData dummy).trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply measure_mono
  intro e failed
  obtain ⟨fuel,w,reference,setup,wrong⟩ := failed
  obtain ⟨prior,reached,work,progress,accepted⟩ := w.accepted
  exact ⟨fuel,w,reference,setup,prior,reached,work,progress,accepted,cases w.ctx w.memory e.2 prior reached work progress accepted dummy _ wrong⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindRadixLookup
