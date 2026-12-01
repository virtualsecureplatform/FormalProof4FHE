module
public import FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupHealing
public import FormalProof4FHE.HasteBoots.SeedOrderIdentityWork
@[expose] public section

/-! Actual completed constructed Gold callers with a false original identity
inherit the adaptive specified byte-machine work bound. Every allocation,
geometry, calibration, scalar and receipt certificate is derived. The helper
anchor is recovered from an actual failing execution, including its call.
This is not yet the public PBS/attacker-work refinement. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldNativeIdentityWork
open ClassicalGoldRoleBundle (Bundle Stage)
open ConstructedGoldNativeScalarSource (Original)
open ConstructedGoldNativeLookupAllocation (allocation helperTarget helperRole sourceRole)
open NativePrefixCodec (Vector)
open NativeRootMessage (Digest)
open NativeGoldBatchOpening (Opening)
open InputIndexedOracle (Input World law)
open OracleProgram (Program run)
open PrivateCoinReplay (Tape)
open PrivateCoinByteMachine (Instruction)
open InterpreterScalarLifetime (privateProgram)
open MeasureTheory
noncomputable section

variable (Memory : Type) (bundle : Bundle) (stage : Stage) (roots : Vector Digest)
    (template : NativeGoldHelperVerification.Context (Vector Opening))

local notation "Ctx" => ConstructedGoldNativeLookupContext.context bundle stage roots template
local notation "Alloc" => allocation bundle stage roots template

/-- Only actual caller execution, its shared observations and original
serialization domains are stored. No recovered job or analysis fact is an
input to this record. -/
structure Caller {A : Type} (program : Program A) (world : World) where
  chooseHelper : NativeGoldPcsProgram.Scheduler Memory
  chooseBatch : NativeGoldBatchPcsProgram.Scheduler Memory
  memory : Memory
  lookup : NativeGoldLookupVerification.Prepared Memory
  progress : NativeSharedSourceClaims.Progress
  after : NativeDeferredBatchVerification.Progress Memory
  executed : (run (NativeGoldLookupVerification.program Ctx chooseHelper chooseBatch memory) world).run.1.phase =
    .batches lookup progress (.verification (.done after))
  original : Original stage
  observed : (run (NativeGoldLookupVerification.program Ctx chooseHelper chooseBatch memory) world).run.2.Sublist
    (run program world).run.2
  framed : NativeTranscriptFraming.Framed (Ctx).parent
  parentDomain : NativeLookupParentFraming.Domain (Ctx).registry.val (Ctx).requests
  registryFits : ∀ sources : Vector NativeCanonicalLookupWire.Source,
    (run (NativeSharedLookupParent.contexts NativeGoldBlockCode.description.row (Ctx).registry.val) world).run.1 = some sources.val →
      (NativeCanonicalLookupWire.sourcesCodec.encode sources).length < TranscriptFrame.lengthLimit
  proofDomain : SharedProofSerializationDomain.Domain (Ctx).proof

variable {Memory bundle stage roots template}
variable {A : Type} {program : Program A} {world : World}

namespace Caller

def origin (caller : Caller Memory bundle stage roots template program world) :=
  ConstructedGoldNativeLookupScalarReceipts.origin bundle stage roots template caller.chooseHelper caller.chooseBatch
    caller.memory world caller.lookup caller.progress caller.after caller.executed

/-- Recover the original ordinal's actual job from completion. -/
def job (caller : Caller Memory bundle stage roots template program world) (index : Fin caller.origin.ready.jobs.length) :=
  Classical.choice (LookupExecutionJob.recover caller.origin index)

def data (caller : Caller Memory bundle stage roots template program world) (index : Fin caller.origin.ready.jobs.length) :=
  ConstructedGoldNativeLookupJob.data bundle stage roots template caller.chooseHelper caller.chooseBatch caller.memory world
    caller.lookup caller.progress caller.after caller.executed caller.original program caller.observed caller.framed
    caller.parentDomain caller.registryFits caller.proofDomain index (caller.job index)

/-- Comparison with the original public source/helper expression, using the
actual initial statement slot and the internally recovered native job. -/
def InitialFalse (caller : Caller Memory bundle stage roots template program world)
    (index : Fin caller.origin.ready.jobs.length) (dummy : Digest) : Prop :=
  ScalarChainHealing.value (2*index.val+1) caller.origin.ready.statement.claims.val ≠
    some (CanonicalAllocatedIdentity.truth (caller.data index) dummy)

/-- All admission fields of the existing adaptive identity witness follow
from the native caller and original domains, without seed-order safety. -/
theorem witness (caller : Caller Memory bundle stage roots template program world)
    (index : Fin caller.origin.ready.jobs.length) (dummy : Digest) (initial : caller.InitialFalse index dummy) :
    Nonempty (SeedOrderIdentityWork.Witness (Memory := Memory) Ctx Alloc program dummy world) := by
  obtain ⟨framing⟩ := ConstructedGoldNativeLookupHealing.read_framing bundle stage roots template caller.chooseHelper caller.chooseBatch
    caller.memory world caller.lookup caller.progress caller.after caller.executed caller.original program caller.observed
    caller.framed caller.parentDomain caller.registryFits caller.proofDomain index (caller.job index)
  obtain ⟨frames,decoded⟩ := ConstructedGoldNativeLookupIdentity.scalar_decoded bundle stage roots template caller.chooseHelper
    caller.chooseBatch caller.memory world caller.lookup caller.progress caller.after caller.executed caller.proofDomain
  obtain ⟨before,bytes,valid⟩ := caller.framed
  exact ⟨⟨caller.data index,caller.proofDomain.rootsFit,frames,decoded,
    ConstructedGoldNativeLookupIdentity.statement_fits bundle stage roots template caller.chooseHelper caller.chooseBatch caller.memory
      world caller.lookup caller.progress caller.after caller.executed caller.proofDomain,
    ConstructedGoldNativeLookupIdentity.round_domain bundle stage roots template caller.chooseHelper caller.chooseBatch caller.memory
      world caller.lookup caller.progress caller.after caller.executed caller.proofDomain,
    framing,before,bytes,valid,caller.parentDomain,initial⟩⟩

/-- The lifetime anchor comes from the actual original accepted helper call,
including its root, query, claimed row and opening. -/
theorem helper_receipt (caller : Caller Memory bundle stage roots template program world)
    (index : Fin caller.origin.ready.jobs.length) :
    ∃ receipt : NativeGoldHelperVerification.Receipt Memory,
      caller.lookup.helpers.receipts[(caller.job index).view.checked.ordinal]? = some receipt ∧
      receipt ∈ caller.lookup.helpers.receipts := by
  have helpers := OpeningReceiptProofSource.helper_execution Ctx caller.chooseHelper caller.chooseBatch caller.memory world
    caller.lookup caller.progress caller.after caller.executed
  obtain ⟨receipt,atReceipt,member,_,_,_,_,_,_⟩ := LookupHelperClaimMeaning.checked_receipt Ctx caller.chooseHelper caller.memory world
    caller.lookup.body caller.lookup.plan caller.lookup.helpers helpers (caller.job index).view.checked
    (List.mem_of_getElem? (caller.job index).view.checkedAt)
  exact ⟨receipt,atReceipt,member⟩

end Caller

variable (Memory bundle stage roots template)
    (code : List Instruction) (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest)

/-- Some runtime horizon contains the actual completed caller and a false
original identity. No geometric, extraction or event-inclusion certificate
is assumed. The original native observations occur in that same program. -/
def Failure (execution : Tape × World) : Prop :=
  ∃ fuel, ∃ caller : Caller Memory bundle stage roots template (privateProgram code publicData execution.1 privateData fuel) execution.2,
    ∃ index : Fin caller.origin.ready.jobs.length, caller.InitialFalse index dummy

theorem covered (execution : Tape × World)
    (failed : Failure Memory bundle stage roots template code publicData privateData dummy execution) :
    SeedOrderIdentityWork.Failure Memory Ctx Alloc code publicData privateData dummy execution := by
  obtain ⟨fuel,caller,index,initial⟩ := failed
  exact ⟨fuel,caller.witness index dummy initial⟩

/-- Shared hash/receipt and seed-order charges, plus the original scalar and
independent helper/source PCS charges, are all included in this rate. No
helper target, role or compatibility certificate is an input. -/
theorem bound (coins : Measure Tape) :
    (coins.prod law) {execution | Failure Memory bundle stage roots template code publicData privateData dummy execution} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData * SeedOrderIdentityWork.rate := by
  classical
  by_cases present : ∃ execution, Failure Memory bundle stage roots template code publicData privateData dummy execution
  · obtain ⟨execution,_,caller,index,_⟩ := present
    obtain ⟨receipt,_,_⟩ := caller.helper_receipt index
    have included : {execution | Failure Memory bundle stage roots template code publicData privateData dummy execution} ⊆
        {execution | SeedOrderIdentityWork.Failure Memory Ctx Alloc code publicData privateData dummy execution} :=
      fun execution failed => covered Memory bundle stage roots template code publicData privateData dummy execution failed
    exact (measure_mono included).trans
      (SeedOrderIdentityWork.bound Memory Ctx Alloc code publicData privateData dummy
        (helperTarget bundle stage roots template receipt.call) rfl rfl (helperRole stage)
        (ConstructedGoldNativeLookupAllocation.helper_admitted bundle stage roots template receipt.call)
        (fun _ => sourceRole stage) (ConstructedGoldNativeLookupAllocation.source_admitted bundle stage roots template) coins)
  · have empty : {execution | Failure Memory bundle stage roots template code publicData privateData dummy execution} = ∅ := by
      ext execution
      simp only [Set.mem_ofPred_eq,Set.mem_empty_iff_false,iff_false]
      exact fun failed => present ⟨execution,failed⟩
    rw [empty,measure_empty]
    exact zero_le

/-- A bound for false native identity claims in the specified byte-machine
work model, across all runtime horizons and original job ordinals. Public
PBS falsity and the attacker-work conversion are separate remaining steps. -/
theorem work_128 (coins : Measure Tape) :
    (2 : ENNReal)^128 * (coins.prod law) {execution | Failure Memory bundle stage roots template code publicData privateData dummy execution} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData := by
  calc
    _ ≤ (2 : ENNReal)^128 * (PrivateCoinByteWork.expectedWork coins code publicData privateData * SeedOrderIdentityWork.rate) :=
      mul_le_mul' le_rfl (bound Memory bundle stage roots template code publicData privateData dummy coins)
    _ ≤ (2 : ENNReal)^128 * (PrivateCoinByteWork.expectedWork coins code publicData privateData * (1/(2 : ENNReal)^128)) :=
      mul_le_mul' le_rfl (mul_le_mul' le_rfl SeedOrderIdentityWork.rate_le_128)
    _ = PrivateCoinByteWork.expectedWork coins code publicData privateData * ((2 : ENNReal)^128*(1/(2 : ENNReal)^128)) := by ac_rfl
    _ = _ := by rw [one_div,ENNReal.mul_inv_cancel (by norm_num) (by norm_num),mul_one]

end
end FormalProof4FHE.HasteBoots.ConstructedGoldNativeIdentityWork
