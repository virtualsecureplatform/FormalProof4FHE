module
public import FormalProof4FHE.HasteBoots.CanonicalLookupEquality
public import FormalProof4FHE.HasteBoots.CanonicalLookupMembership
public import FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupChallengeWork
@[expose] public section

/-! Full original native tuple nonmembership of constructed Gold callers
enters the joint adaptive lookup/PCS/hash/reference ledger. Native arithmetic,
EQ, compression and reciprocal branches share the same actual caller and
public source/helper families. Every recovery and calibration admission is
derived at this typed boundary. Work is the specified byte-machine counter. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupMembershipWork
open ClassicalGoldRoleBundle (Bundle Stage)
open ConstructedGoldNativeLookupChallengeWork (RebuiltCaller)
open ConstructedGoldNativeLookupAllocation (allocation helperTarget helperRole sourceRole)
open NativePrefixCodec (Vector)
open NativeRootMessage (Digest)
open NativeGoldBatchOpening (Opening)
open InputIndexedOracle (Input World law)
open OracleProgram (Program)
open PrivateCoinReplay (Tape)
open PrivateCoinByteMachine (Instruction)
open InterpreterScalarLifetime (privateProgram)
open MeasureTheory
noncomputable section

variable (Memory : Type) (bundle : Bundle) (stage : Stage) (roots : Vector Digest)
    (template : NativeGoldHelperVerification.Context (Vector Opening))

local notation "Ctx" => ConstructedGoldNativeLookupContext.context bundle stage roots template
local notation "Alloc" => allocation bundle stage roots template

variable (code : List Instruction) (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest)

/-- An actual completed rebuilt caller has an original active source tuple
outside its public request table. No scalar failure, accepted polynomial,
chosen challenge, kernel event or event-inclusion certificate is assumed. -/
def Failure (execution : Tape × World) : Prop :=
  ∃ fuel, ∃ caller : RebuiltCaller Memory bundle stage roots template
      (privateProgram code publicData execution.1 privateData fuel) execution.2,
    ∃ index : Fin caller.toCaller.origin.ready.jobs.length,
      CanonicalLookupMembership.Nonmember (caller.toCaller.data index) dummy

/-- Native nonmembership reaches the complete original adaptive ledger.
The helper call only anchors its fixed parameters/profile; the final bound
recovers that anchor from an actual original failing helper receipt. -/
theorem covered (call : NativeSharedLookupHelpers.Call NativeGoldPcsOpening.Opening) (execution : Tape × World)
    (failed : Failure Memory bundle stage roots template code publicData privateData dummy execution) :
    (∃ fuel, PrivateCoinSeedOrderProbability.Bad code publicData privateData fuel execution) ∨
      (∃ fuel, PrivateCoinAllLookupChallengeProbability.Event code publicData privateData dummy fuel execution) ∨
      (∃ fuel, GlobalReferenceBad.Bad (privateProgram code publicData execution.1 privateData fuel) dummy execution.2) ∨
      PrivateCoinJointPcsLedger.Pcs Memory Memory code publicData privateData dummy (helperTarget bundle stage roots template call)
        (RegistryPublicSource.context Ctx)
        (RegistryPublicSource.origin Ctx (Alloc).entries (Alloc).reachable (Alloc).references
          (AllocatedLookupContext.assemble_spec (Alloc).entries (Alloc).helperHandle (Alloc).references (Alloc).template Ctx (Alloc).assembled).1)
        (NativeBrakedownCalibration.radius .goldilocks (helperRole stage))
        (fun _ => NativeBrakedownCalibration.radius .goldilocks (sourceRole stage)) execution := by
  classical
  obtain ⟨fuel,caller,index,bad⟩ := failed
  by_cases safe : ¬SeedQuoteOrder.Bad OracleProgramMachine.step
      (privateProgram code publicData execution.1 privateData fuel) execution.2
  · right
    let data := caller.toCaller.data index
    have valid := LookupRequestRebuild.valid caller.rebuilt
    rcases CanonicalLookupMembership.nonmember_covered data valid dummy bad with initial | equality | compression | reciprocal
    · obtain ⟨frames,decoded⟩ := ConstructedGoldNativeLookupIdentity.scalar_decoded bundle stage roots template caller.chooseHelper
        caller.chooseBatch caller.memory execution.2 caller.lookup caller.progress caller.after caller.executed caller.proofDomain
      obtain ⟨before,bytes,validFrames⟩ := caller.framed
      let witness : CanonicalPairedIdentityWork.Witness (Memory := Memory) Ctx Alloc
          (privateProgram code publicData execution.1 privateData fuel) dummy execution.2 :=
        ⟨data,caller.proofDomain.rootsFit,frames,decoded,
          ConstructedGoldNativeLookupIdentity.statement_fits bundle stage roots template caller.chooseHelper caller.chooseBatch
            caller.memory execution.2 caller.lookup caller.progress caller.after caller.executed caller.proofDomain,
          ConstructedGoldNativeLookupIdentity.round_domain bundle stage roots template caller.chooseHelper caller.chooseBatch
            caller.memory execution.2 caller.lookup caller.progress caller.after caller.executed caller.proofDomain,
          ConstructedGoldNativeLookupChallenges.framing caller.toCaller index,safe,before,bytes,validFrames,caller.parentDomain,initial⟩
      rcases CanonicalPairedIdentityWork.covered Memory Ctx Alloc code publicData privateData dummy
          (helperTarget bundle stage roots template call) rfl rfl (helperRole stage)
          (ConstructedGoldNativeLookupAllocation.helper_admitted bundle stage roots template call)
          (fun _ => sourceRole stage) (ConstructedGoldNativeLookupAllocation.source_admitted bundle stage roots template)
          execution ⟨fuel,⟨witness⟩⟩ with scalar | pcs
      · obtain ⟨horizon,event⟩ := scalar
        exact Or.inl ⟨horizon,Or.inl (Or.inl (Or.inl event))⟩
      · exact Or.inr (Or.inr pcs)
    · obtain ⟨before,bytes,validFrames⟩ := caller.framed
      have event := CanonicalLookupEquality.covered data caller.proofDomain.rootsFit
        (ConstructedGoldNativeLookupChallenges.framing caller.toCaller index) caller.parentDomain before bytes validFrames dummy safe equality
      exact Or.inl ⟨fuel,Or.inl (Or.inl (Or.inr event))⟩
    · rcases ConstructedGoldNativeLookupChallenges.compression_covered caller.toCaller caller.policy caller.requests caller.rebuilt
          index dummy compression with seed | event
      · exact (safe seed).elim
      · exact Or.inl ⟨fuel,Or.inr event⟩
    · rcases ConstructedGoldNativeLookupChallenges.reciprocal_covered caller.toCaller caller.policy caller.requests caller.rebuilt
          index dummy reciprocal with seed | event
      · exact (safe seed).elim
      · exact Or.inl ⟨fuel,Or.inl (Or.inr event)⟩
  · exact Or.inl ⟨fuel,not_not.mp safe⟩

/-- All original failure branches share one joint reference/hash/PCS
ledger and one seed-order charge, with retained-object-derived calibration
and an actual helper receipt recovered from a failing execution. -/
theorem bound (coins : Measure Tape) :
    (coins.prod law) {execution | Failure Memory bundle stage roots template code publicData privateData dummy execution} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData * LookupMembershipWork.rate := by
  classical
  by_cases present : ∃ execution, Failure Memory bundle stage roots template code publicData privateData dummy execution
  · obtain ⟨execution,_,caller,index,_⟩ := present
    obtain ⟨receipt,_,_⟩ := caller.toCaller.helper_receipt index
    let target := helperTarget bundle stage roots template receipt.call
    let helperOrigin := AllocatedOpeningLifetimeBound.helperOrigin Ctx (Alloc).entries (Alloc).reachable (Alloc).helperHandle
      (Alloc).references (Alloc).template (Alloc).assembled target rfl
    let sourceOrigin := RegistryPublicSource.origin Ctx (Alloc).entries (Alloc).reachable (Alloc).references
      (AllocatedLookupContext.assemble_spec (Alloc).entries (Alloc).helperHandle (Alloc).references (Alloc).template Ctx (Alloc).assembled).1
    have admitted := ConstructedGoldNativeLookupAllocation.helper_admitted bundle stage roots template receipt.call
    have width : 3 ≤ target.parameters.width.val := by
      rw [admitted.width]
      cases helperRole stage <;> decide +kernel
    have included : {execution | Failure Memory bundle stage roots template code publicData privateData dummy execution} ⊆
        {execution | ∃ fuel, PrivateCoinSeedOrderProbability.Bad code publicData privateData fuel execution} ∪
        {execution | (∃ fuel, PrivateCoinAllLookupChallengeProbability.Event code publicData privateData dummy fuel execution) ∨
          (∃ fuel, GlobalReferenceBad.Bad (privateProgram code publicData execution.1 privateData fuel) dummy execution.2) ∨
          PrivateCoinJointPcsLedger.Pcs Memory Memory code publicData privateData dummy target (RegistryPublicSource.context Ctx)
            sourceOrigin (NativeBrakedownCalibration.radius .goldilocks (helperRole stage))
            (fun _ => NativeBrakedownCalibration.radius .goldilocks (sourceRole stage)) execution} := by
      intro execution failed
      exact covered Memory bundle stage roots template code publicData privateData dummy receipt.call execution failed
    apply (measure_mono included).trans ((measure_union_le _ _).trans ?_)
    apply (add_le_add (PrivateCoinSeedOrderProbability.lifetime_le_159 coins code publicData privateData)
      (CanonicalAllLookupJointWorkBound.bound Memory Memory code publicData privateData dummy (Ctx).parent.profile target helperOrigin
        (helperRole stage) admitted width (RegistryPublicSource.context Ctx) sourceOrigin (fun _ => sourceRole stage)
        (ConstructedGoldNativeLookupAllocation.source_admitted bundle stage roots template)
        (IndexedSourceFieldReduction.registry_profiles Ctx) coins)).trans
    exact le_of_eq (by rw [LookupMembershipWork.rate,mul_add,add_comm])
  · have empty : {execution | Failure Memory bundle stage roots template code publicData privateData dummy execution} = ∅ := by
      ext execution
      simp only [Set.mem_ofPred_eq,Set.mem_empty_iff_false,iff_false]
      exact fun failed => present ⟨execution,failed⟩
    rw [empty,measure_empty]
    exact zero_le

/-- Full original tuple nonmembership of completed constructed native Gold
callers satisfies the 128-bit specified-work bound over all runtime horizons
and job ordinals. Public PBS and attacker-work refinements remain separate. -/
theorem work_128 (coins : Measure Tape) :
    (2 : ENNReal)^128 * (coins.prod law) {execution | Failure Memory bundle stage roots template code publicData privateData dummy execution} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData := by
  calc
    _ ≤ (2 : ENNReal)^128 * (PrivateCoinByteWork.expectedWork coins code publicData privateData * LookupMembershipWork.rate) :=
      mul_le_mul' le_rfl (bound Memory bundle stage roots template code publicData privateData dummy coins)
    _ ≤ (2 : ENNReal)^128 * (PrivateCoinByteWork.expectedWork coins code publicData privateData * (1/(2 : ENNReal)^128)) :=
      mul_le_mul' le_rfl (mul_le_mul' le_rfl LookupMembershipWork.rate_le_128)
    _ = PrivateCoinByteWork.expectedWork coins code publicData privateData * ((2 : ENNReal)^128*(1/(2 : ENNReal)^128)) := by ac_rfl
    _ = _ := by rw [one_div,ENNReal.mul_inv_cancel (by norm_num) (by norm_num),mul_one]

end
end FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupMembershipWork
