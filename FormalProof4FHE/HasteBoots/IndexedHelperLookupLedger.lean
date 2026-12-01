module
public import FormalProof4FHE.HasteBoots.CanonicalAllLookupJointPcsLedger
@[expose] public section

/-! Finite original helper parameter classes and an indexed source family
share the original lookup/reference/hash ledger. The helper classes retain
actual native lifetime witnesses; all common bad events are charged once. -/
namespace FormalProof4FHE.HasteBoots.IndexedHelperLookupLedger
open MeasureTheory
open InputIndexedOracle (Input World law)
open PrivateCoinReplay (Tape)
open PrivateCoinByteMachine (Instruction)
open InterpreterScalarLifetime (privateProgram)
open NativeRootMessage (Digest)
noncomputable section

variable {H I : Type} (HelperMemory SourceMemory : Type) (code : List Instruction) (publicData : Input)
  (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest)
  (helper : H → NativeGoldPcsExecution.Context) (source : I → NativeGoldBatchPcsProgram.Context)
  (sourceOrigin : (i : I) → CacheBackedCodeOrigin.Origin (source i)) (helperRadius : H → ℕ) (sourceRadius : I → ℕ)

def Opening (fuel : ℕ) (execution : Tape × World) : Prop :=
  let program := privateProgram code publicData execution.1 privateData fuel
  (∃ h, SingleOpeningLifetimeSoundness.Failure HelperMemory dummy (helper h) (helperRadius h)
    (SingleOpeningLifetimeSoundness.clean program) id OracleProgramMachine.step execution.2) ∨
  ∃ i, CacheBackedBatchLifetimeSoundness.Failure SourceMemory dummy (source i) (sourceOrigin i) (sourceRadius i)
    (SingleOpeningLifetimeSoundness.clean program) id OracleProgramMachine.step execution.2

def Pcs (execution : Tape × World) : Prop := ∃ fuel,
  let program := privateProgram code publicData execution.1 privateData fuel
  SingleOpeningLifetimeSoundness.SourceBad dummy (SingleOpeningLifetimeSoundness.clean program) id OracleProgramMachine.step execution.2 ∨
    Opening HelperMemory SourceMemory code publicData privateData dummy helper source sourceOrigin helperRadius sourceRadius fuel execution

theorem outside_hash (execution : Tape × World)
    (safe : ¬∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution) :
    Pcs HelperMemory SourceMemory code publicData privateData dummy helper source sourceOrigin helperRadius sourceRadius execution ↔
      ∃ fuel, Opening HelperMemory SourceMemory code publicData privateData dummy helper source sourceOrigin helperRadius sourceRadius fuel execution := by
  constructor
  · rintro ⟨fuel,hash | opening⟩
    · exact False.elim (safe ⟨fuel,(PrivateCoinSharedHash.source_bad_iff _ dummy execution.2).mp hash⟩)
    · exact ⟨fuel,opening⟩
  · rintro ⟨fuel,opening⟩
    exact ⟨fuel,Or.inr opening⟩

theorem include_family {J : Type} (h : H) (embed : J → I) (execution : Tape × World)
    (failed : PrivateCoinJointPcsLedger.Pcs HelperMemory SourceMemory code publicData privateData dummy (helper h)
      (fun j => source (embed j)) (fun j => sourceOrigin (embed j)) (helperRadius h) (fun j => sourceRadius (embed j)) execution) :
    Pcs HelperMemory SourceMemory code publicData privateData dummy helper source sourceOrigin helperRadius sourceRadius execution := by
  obtain ⟨fuel,hash | single | ⟨i,batch⟩⟩ := failed
  · exact ⟨fuel,Or.inl hash⟩
  · exact ⟨fuel,Or.inr (Or.inl ⟨h,single⟩)⟩
  · exact ⟨fuel,Or.inr (Or.inr ⟨embed i,batch⟩)⟩

theorem bound (coins : Measure Tape) :
    (coins.prod law) {execution | (∃ fuel, PrivateCoinAllLookupChallengeProbability.Event code publicData privateData dummy fuel execution) ∨
      (∃ fuel, GlobalReferenceBad.Bad (privateProgram code publicData execution.1 privateData fuel) dummy execution.2) ∨
      Pcs HelperMemory SourceMemory code publicData privateData dummy helper source sourceOrigin helperRadius sourceRadius execution} ≤
      (coins.prod law) {execution | PrivateCoinSharedHash.Other code publicData privateData execution} +
      (coins.prod law) {execution | (∃ fuel, Opening HelperMemory SourceMemory code publicData privateData dummy helper source sourceOrigin helperRadius sourceRadius fuel execution) ∧
        (¬∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution) ∧
        ¬PrivateCoinSharedHash.Other code publicData privateData execution} +
      PrivateCoinByteWork.expectedWork coins code publicData privateData * (PrivateCoinSharedHash.rate+PrivateCoinAllLookupChallengeProbability.rate) := by
  let root := {execution : Tape × World | ∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution}
  let other := {execution : Tape × World | PrivateCoinSharedHash.Other code publicData privateData execution}
  let residual := {execution : Tape × World | (∃ fuel, Opening HelperMemory SourceMemory code publicData privateData dummy helper source sourceOrigin helperRadius sourceRadius fuel execution) ∧ execution ∉ root ∧ execution ∉ other}
  let scalar := {execution : Tape × World | (∃ fuel, PrivateCoinAllLookupChallengeProbability.Event code publicData privateData dummy fuel execution) ∧
    ¬∃ fuel, PrivateCoinAllLookupChallengeProbability.Bad code publicData privateData dummy fuel execution}
  have included : {execution | (∃ fuel, PrivateCoinAllLookupChallengeProbability.Event code publicData privateData dummy fuel execution) ∨
      (∃ fuel, GlobalReferenceBad.Bad (privateProgram code publicData execution.1 privateData fuel) dummy execution.2) ∨
      Pcs HelperMemory SourceMemory code publicData privateData dummy helper source sourceOrigin helperRadius sourceRadius execution} ⊆
      (other ∪ residual) ∪ (root ∪ scalar) := by
    intro execution occurred
    by_cases hash : execution ∈ root
    · exact Or.inr (Or.inl hash)
    by_cases bad : execution ∈ other
    · exact Or.inl (Or.inl bad)
    rcases occurred with healing | reference | pcs
    · refine Or.inr (Or.inr ⟨healing,?_⟩)
      change ¬∃ fuel, PrivateCoinScalarProbability.Bad code publicData privateData dummy fuel execution
      rw [PrivateCoinSharedHash.bad_split]
      exact not_or_intro hash bad
    · have split : ∃ fuel, PrivateCoinScalarProbability.Bad code publicData privateData dummy fuel execution := reference
      rw [PrivateCoinSharedHash.bad_split] at split
      exact Or.inl (Or.inl (split.resolve_left hash))
    · exact Or.inl (Or.inr ⟨(outside_hash HelperMemory SourceMemory code publicData privateData dummy helper source sourceOrigin helperRadius sourceRadius execution hash).mp pcs,hash,bad⟩)
  apply (measure_mono included).trans
  calc
    _ ≤ ((coins.prod law) other + (coins.prod law) residual) +
        (PrivateCoinByteWork.expectedWork coins code publicData privateData * PrivateCoinSharedHash.rate +
          PrivateCoinByteWork.expectedWork coins code publicData privateData * PrivateCoinAllLookupChallengeProbability.rate) :=
      (measure_union_le _ _).trans (add_le_add (measure_union_le _ _)
        ((measure_union_le _ _).trans (add_le_add (PrivateCoinSharedHash.lifetime_bound coins code publicData privateData dummy)
          (PrivateCoinAllLookupChallengeProbability.safe_bound coins code publicData privateData dummy))))
    _ = _ := by rw [mul_add]; rfl

end
end FormalProof4FHE.HasteBoots.IndexedHelperLookupLedger
