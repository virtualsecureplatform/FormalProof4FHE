module
public import FormalProof4FHE.HasteBoots.IndexedHelperLookupWork
public import FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupRoles
@[expose] public section

/-! Every original Gold lookup parameter role shares one dynamic native
membership ledger. At most two helper classes are anchored by actual failing
receipts; no representative execution is invented for an absent class.
All stages/views/slots share one source, hash, reference and challenge charge.
Work is still the specified byte-machine counter. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldNativeAllLookupMembershipWork
open ClassicalGoldRoleBundle (Bundle Stage)
open ConstructedGoldNativeLookupRoles (helperClass source sourceOrigin sourceRole)
open ConstructedGoldNativeLookupViews (View)
open ConstructedGoldNativeLookupChallengeWork (RebuiltCaller)
open ConstructedGoldNativeLookupAllocation (helperTarget)
open InputIndexedOracle (Input World law)
open NativeRootMessage (Digest)
open PrivateCoinReplay (Tape)
open PrivateCoinByteMachine (Instruction)
open InterpreterScalarLifetime (privateProgram)
open MeasureTheory
noncomputable section

variable (Memory : Type) (bundle : Bundle) (profile : Digest)
    (code : List Instruction) (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest)

def Failure (execution : Tape × World) : Prop :=
  ∃ stage, ConstructedGoldNativeDynamicLookupMembershipWork.Failure Memory bundle stage profile code publicData privateData dummy execution

theorem include_stage (stage : Stage) (execution : Tape × World)
    (failed : ConstructedGoldNativeDynamicLookupMembershipWork.Failure Memory bundle stage profile code publicData privateData dummy execution) :
    Failure Memory bundle profile code publicData privateData dummy execution := ⟨stage,failed⟩

def Active (side : Bool) : Prop :=
  ∃ stage, helperClass stage = side ∧
    ∃ execution, ConstructedGoldNativeDynamicLookupMembershipWork.Failure Memory bundle stage profile code publicData privateData dummy execution

abbrev HelperIndex := {side : Bool // Active Memory bundle profile code publicData privateData dummy side}

noncomputable instance helperIndexFintype : Fintype (HelperIndex Memory bundle profile code publicData privateData dummy) :=
  Fintype.ofFinite _

theorem helper_count : Fintype.card (HelperIndex Memory bundle profile code publicData privateData dummy) ≤ 2 := by
  simpa only [Fintype.card_bool] using (Fintype.card_subtype_le (Active Memory bundle profile code publicData privateData dummy))

/-- Each anchor retains an actual accepted helper receipt, its original
caller/job position, and actual tuple nonmembership in that same execution. -/
structure Anchor (side : Bool) where
  stage : Stage
  view : View profile
  receipt : NativeGoldHelperVerification.Receipt Memory
  selected : helperClass stage = side
  realized : ∃ execution : Tape × World, ∃ fuel,
    ∃ caller : RebuiltCaller Memory bundle stage view.roots view.template
      (privateProgram code publicData execution.1 privateData fuel) execution.2,
    ∃ index : Fin caller.toCaller.origin.ready.jobs.length,
      caller.lookup.helpers.receipts[(caller.toCaller.job index).view.checked.ordinal]? = some receipt ∧
      receipt ∈ caller.lookup.helpers.receipts ∧ CanonicalLookupMembership.Nonmember (caller.toCaller.data index) dummy

theorem anchor_exists (h : HelperIndex Memory bundle profile code publicData privateData dummy) :
    Nonempty (Anchor Memory bundle profile code publicData privateData dummy h.val) := by
  obtain ⟨stage,selected,execution,failed⟩ := h.property
  obtain ⟨fuel,view,caller,index,bad⟩ := failed
  obtain ⟨receipt,atReceipt,member⟩ := caller.toCaller.helper_receipt index
  refine ⟨⟨stage,view,receipt,selected,?_⟩⟩
  exact ⟨execution,fuel,caller,index,atReceipt,member,bad⟩

def anchor (h : HelperIndex Memory bundle profile code publicData privateData dummy) :=
  Classical.choice (anchor_exists Memory bundle profile code publicData privateData dummy h)

def helper (h : HelperIndex Memory bundle profile code publicData privateData dummy) : NativeGoldPcsExecution.Context :=
  let actual := anchor Memory bundle profile code publicData privateData dummy h
  helperTarget bundle actual.stage actual.view.roots actual.view.template actual.receipt.call

def helperRole (h : HelperIndex Memory bundle profile code publicData privateData dummy) :=
  ConstructedGoldNativeLookupAllocation.helperRole (anchor Memory bundle profile code publicData privateData dummy h).stage

def helperOrigin (h : HelperIndex Memory bundle profile code publicData privateData dummy) :
    CacheBackedSingleOpening.Origin (helper Memory bundle profile code publicData privateData dummy h) :=
  let actual := anchor Memory bundle profile code publicData privateData dummy h
  ConstructedGoldNativeLookupViews.helperOrigin bundle actual.stage actual.view actual.receipt.call

theorem helper_admitted : ∀ h, SingleOpeningCalibration.Matches (helper Memory bundle profile code publicData privateData dummy h)
    (helperRole Memory bundle profile code publicData privateData dummy h) := by
  intro h
  let actual := anchor Memory bundle profile code publicData privateData dummy h
  exact ConstructedGoldNativeLookupViews.helper_admitted bundle actual.stage actual.view actual.receipt.call

theorem helper_width : ∀ h, 3 ≤ (helper Memory bundle profile code publicData privateData dummy h).parameters.width.val := by
  intro h
  rw [(helper_admitted Memory bundle profile code publicData privateData dummy h).width]
  cases helperRole Memory bundle profile code publicData privateData dummy h <;> decide +kernel

local notation "Helpers" => helper Memory bundle profile code publicData privateData dummy
local notation "HelperRoles" => helperRole Memory bundle profile code publicData privateData dummy

theorem covered (execution : Tape × World) (failed : Failure Memory bundle profile code publicData privateData dummy execution) :
    (∃ fuel, PrivateCoinSeedOrderProbability.Bad code publicData privateData fuel execution) ∨
      (∃ fuel, PrivateCoinAllLookupChallengeProbability.Event code publicData privateData dummy fuel execution) ∨
      (∃ fuel, GlobalReferenceBad.Bad (privateProgram code publicData execution.1 privateData fuel) dummy execution.2) ∨
      IndexedHelperLookupLedger.Pcs Memory Memory code publicData privateData dummy Helpers (source bundle profile) (sourceOrigin bundle profile)
        (fun h => NativeBrakedownCalibration.radius .goldilocks (HelperRoles h))
        (fun i => NativeBrakedownCalibration.radius .goldilocks (sourceRole i)) execution := by
  obtain ⟨stage,original⟩ := failed
  let h : HelperIndex Memory bundle profile code publicData privateData dummy := ⟨helperClass stage,⟨stage,rfl,execution,original⟩⟩
  let actual := anchor Memory bundle profile code publicData privateData dummy h
  obtain ⟨fuel,view,caller,index,bad⟩ := original
  rcases ConstructedGoldNativeLookupMembershipWork.covered Memory bundle stage view.roots view.template code publicData privateData dummy
      actual.receipt.call execution ⟨fuel,caller,index,bad⟩ with seed | challenge | reference | pcs
  · exact Or.inl seed
  · exact Or.inr (Or.inl challenge)
  · exact Or.inr (Or.inr (Or.inl reference))
  · right; right; right
    have selected : helperClass stage = helperClass actual.stage := actual.selected.symm
    have sameProfile := (ConstructedGoldNativeLookupViews.helper_profile bundle stage view actual.receipt.call).trans
      (ConstructedGoldNativeLookupViews.helper_profile bundle actual.stage actual.view actual.receipt.call).symm
    have anchored := OpeningLifetimeAnchorTransport.pcs Memory Memory code publicData privateData dummy
      (helperTarget bundle stage view.roots view.template actual.receipt.call) (Helpers h)
      (ConstructedGoldNativeLookupRoles.helper_parameters bundle stage actual.stage selected view actual.view actual.receipt.call)
      sameProfile _ _ _ _ execution pcs
    rw [ConstructedGoldNativeLookupRoles.helper_role_eq stage actual.stage selected] at anchored
    exact IndexedHelperLookupLedger.include_family Memory Memory code publicData privateData dummy Helpers (source bundle profile) (sourceOrigin bundle profile)
      (fun h => NativeBrakedownCalibration.radius .goldilocks (HelperRoles h))
      (fun i => NativeBrakedownCalibration.radius .goldilocks (sourceRole i)) h (fun slot => ⟨stage,view,slot⟩) execution anchored

/-- Every original stage uses the same common ledger. Only the at most two
helper parameter classes receive separate residual costs; no fixed-stage
probability bound, empty verifier anchor or security certificate is supplied. -/
theorem bound (coins : Measure Tape) :
    (coins.prod law) {execution | Failure Memory bundle profile code publicData privateData dummy execution} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData * IndexedHelperLookupWork.rate := by
  have included : {execution | Failure Memory bundle profile code publicData privateData dummy execution} ⊆
      {execution | (∃ fuel, PrivateCoinSeedOrderProbability.Bad code publicData privateData fuel execution) ∨
        (∃ fuel, PrivateCoinAllLookupChallengeProbability.Event code publicData privateData dummy fuel execution) ∨
        (∃ fuel, GlobalReferenceBad.Bad (privateProgram code publicData execution.1 privateData fuel) dummy execution.2) ∨
        IndexedHelperLookupLedger.Pcs Memory Memory code publicData privateData dummy Helpers (source bundle profile) (sourceOrigin bundle profile)
          (fun h => NativeBrakedownCalibration.radius .goldilocks (HelperRoles h))
          (fun i => NativeBrakedownCalibration.radius .goldilocks (sourceRole i)) execution} :=
    fun execution failed => covered Memory bundle profile code publicData privateData dummy execution failed
  exact (measure_mono included).trans
    (IndexedHelperLookupWork.bound Memory Memory code publicData privateData dummy profile Helpers
      (helperOrigin Memory bundle profile code publicData privateData dummy) HelperRoles
      (helper_admitted Memory bundle profile code publicData privateData dummy)
      (helper_width Memory bundle profile code publicData privateData dummy) (helper_count Memory bundle profile code publicData privateData dummy)
      (source bundle profile) (sourceOrigin bundle profile) sourceRole
      (ConstructedGoldNativeLookupRoles.source_admitted bundle profile) (ConstructedGoldNativeLookupRoles.source_profiles bundle profile) coins)

theorem work_128 (coins : Measure Tape) :
    (2 : ENNReal)^128 * (coins.prod law) {execution | Failure Memory bundle profile code publicData privateData dummy execution} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData := by
  calc
    _ ≤ (2 : ENNReal)^128 * (PrivateCoinByteWork.expectedWork coins code publicData privateData * IndexedHelperLookupWork.rate) :=
      mul_le_mul' le_rfl (bound Memory bundle profile code publicData privateData dummy coins)
    _ ≤ (2 : ENNReal)^128 * (PrivateCoinByteWork.expectedWork coins code publicData privateData * (1/(2 : ENNReal)^128)) :=
      mul_le_mul' le_rfl (mul_le_mul' le_rfl IndexedHelperLookupWork.rate_le_128)
    _ = PrivateCoinByteWork.expectedWork coins code publicData privateData * ((2 : ENNReal)^128*(1/(2 : ENNReal)^128)) := by ac_rfl
    _ = _ := by rw [one_div,ENNReal.mul_inv_cancel (by norm_num) (by norm_num),mul_one]

end
end FormalProof4FHE.HasteBoots.ConstructedGoldNativeAllLookupMembershipWork
