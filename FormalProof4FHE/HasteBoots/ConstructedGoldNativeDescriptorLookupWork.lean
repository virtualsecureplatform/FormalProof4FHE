module
public import FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSemantics
public import FormalProof4FHE.HasteBoots.ConstructedGoldNativeAllLookupMembershipWork
@[expose] public section

/-! Original native lookup membership at the constructed descriptor's
physical row/lane addresses inherits the joint all-role work bound. The
source identity is proved from actual retained objects and native execution;
it is not an incoming application or event-inclusion certificate. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldNativeDescriptorLookupWork
open ClassicalGoldRoleBundle (Bundle Stage)
open ConstructedGoldNativeLookupViews (View)
open ConstructedGoldNativeLookupChallengeWork (RebuiltCaller)
open InputIndexedOracle (Input World law)
open NativeRootMessage (Digest)
open PrivateCoinReplay (Tape)
open PrivateCoinByteMachine (Instruction)
open InterpreterScalarLifetime (privateProgram)
open MeasureTheory
noncomputable section

variable (Memory : Type) (bundle : Bundle) (profile : Digest)
    (code : List Instruction) (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest)

/-- Some actual completed native caller has a descriptor tuple, at its
original physical word address, outside its original public request table. -/
def Failure (execution : Tape × World) : Prop :=
  ∃ fuel, ∃ stage : Stage, ∃ view : View profile,
    ∃ caller : RebuiltCaller Memory bundle stage view.roots view.template
      (privateProgram code publicData execution.1 privateData fuel) execution.2,
    ∃ index : Fin caller.toCaller.origin.ready.jobs.length,
      ConstructedGoldNativeLookupSemantics.Nonmember caller.toCaller index dummy

theorem covered (execution : Tape × World) (failed : Failure Memory bundle profile code publicData privateData dummy execution) :
    ConstructedGoldNativeAllLookupMembershipWork.Failure Memory bundle profile code publicData privateData dummy execution := by
  obtain ⟨fuel,stage,view,caller,index,bad⟩ := failed
  exact ⟨stage,fuel,view,caller,index,(ConstructedGoldNativeLookupSemantics.nonmember_iff caller.toCaller index dummy).mp bad⟩

/-- The original semantic family and physical descriptor predicates agree
on this exact program/history; probability measures are not changed. -/
theorem failure_iff (execution : Tape × World) :
    Failure Memory bundle profile code publicData privateData dummy execution ↔
      ConstructedGoldNativeAllLookupMembershipWork.Failure Memory bundle profile code publicData privateData dummy execution := by
  constructor
  · exact covered Memory bundle profile code publicData privateData dummy execution
  · rintro ⟨stage,fuel,view,caller,index,bad⟩
    exact ⟨fuel,stage,view,caller,index,(ConstructedGoldNativeLookupSemantics.nonmember_iff caller.toCaller index dummy).mpr bad⟩

theorem bound (coins : Measure Tape) :
    (coins.prod law) {execution | Failure Memory bundle profile code publicData privateData dummy execution} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData * IndexedHelperLookupWork.rate := by
  have included : {execution | Failure Memory bundle profile code publicData privateData dummy execution} ⊆
      {execution | ConstructedGoldNativeAllLookupMembershipWork.Failure Memory bundle profile code publicData privateData dummy execution} :=
    fun execution failed => covered Memory bundle profile code publicData privateData dummy execution failed
  exact (measure_mono included).trans
    (ConstructedGoldNativeAllLookupMembershipWork.bound Memory bundle profile code publicData privateData dummy coins)

theorem work_128 (coins : Measure Tape) :
    (2 : ENNReal)^128 * (coins.prod law) {execution | Failure Memory bundle profile code publicData privateData dummy execution} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData := by
  have included : {execution | Failure Memory bundle profile code publicData privateData dummy execution} ⊆
      {execution | ConstructedGoldNativeAllLookupMembershipWork.Failure Memory bundle profile code publicData privateData dummy execution} :=
    fun execution failed => covered Memory bundle profile code publicData privateData dummy execution failed
  exact (mul_le_mul' le_rfl (measure_mono included)).trans
    (ConstructedGoldNativeAllLookupMembershipWork.work_128 Memory bundle profile code publicData privateData dummy coins)

end
end FormalProof4FHE.HasteBoots.ConstructedGoldNativeDescriptorLookupWork
