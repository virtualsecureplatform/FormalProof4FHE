module
public import FormalProof4FHE.HasteBoots.LookupPcsFamilyInclusion
@[expose] public section

/-! Reanchor the lifetime ledger while retaining its actual candidate,
constructor origin, scheduler, reads, accepted opening and false claim.
Only the fixed helper parameters/profile of the lifetime anchor are used. -/
namespace FormalProof4FHE.HasteBoots.OpeningLifetimeAnchorTransport
open InputIndexedOracle (Input World)
open NativeRootMessage (Digest)
open NativeGoldPcsExecution (Context)
open PrivateCoinReplay (Tape)
open PrivateCoinByteMachine (Instruction)
noncomputable section

def witness {Memory : Type} {dummy : Digest} {left right : Context} {radius : ℕ} {world : World}
    {log : List NativeTranscript.Observation}
    (parameters : left.parameters = right.parameters) (profile : left.transcript.profile = right.transcript.profile)
    (actual : SingleOpeningLifetimeSoundness.Witness Memory dummy left radius world log) :
    SingleOpeningLifetimeSoundness.Witness Memory dummy right radius world log :=
  {actual with
    sameParameters := actual.sameParameters.trans parameters
    sameProfile := actual.sameProfile.trans profile}

theorem witness_preserved {Memory : Type} {dummy : Digest} {left right : Context} {radius : ℕ} {world : World}
    {log : List NativeTranscript.Observation}
    (parameters : left.parameters = right.parameters) (profile : left.transcript.profile = right.transcript.profile)
    (actual : SingleOpeningLifetimeSoundness.Witness Memory dummy left radius world log) :
    (witness parameters profile actual).candidate = actual.candidate ∧
      HEq (witness parameters profile actual).origin actual.origin ∧
      (witness parameters profile actual).choose = actual.choose ∧
      (witness parameters profile actual).work = actual.work ∧
      (witness parameters profile actual).sample = actual.sample ∧
      HEq (witness parameters profile actual).receipt actual.receipt ∧
      (witness parameters profile actual).decoded = actual.decoded :=
  ⟨rfl,HEq.rfl,rfl,rfl,rfl,HEq.rfl,rfl⟩

theorem single {P S A : Type} (Memory : Type) (dummy : Digest) (left right : Context)
    (parameters : left.parameters = right.parameters) (profile : left.transcript.profile = right.transcript.profile)
    (radius : ℕ) (past : World → NativeTranscript.Execution P) (initial : P → S)
    (step : S → OracleMachine.Command S A) (world : World)
    (failed : SingleOpeningLifetimeSoundness.Failure Memory dummy left radius past initial step world) :
    SingleOpeningLifetimeSoundness.Failure Memory dummy right radius past initial step world := by
  obtain ⟨fuel,⟨actual⟩⟩ := failed
  exact ⟨fuel,⟨witness parameters profile actual⟩⟩

theorem pcs {I : Type} (HelperMemory SourceMemory : Type) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (left right : Context)
    (parameters : left.parameters = right.parameters) (profile : left.transcript.profile = right.transcript.profile)
    (source : I → NativeGoldBatchPcsProgram.Context) (origin : (i : I) → CacheBackedCodeOrigin.Origin (source i))
    (helperRadius : ℕ) (sourceRadius : I → ℕ) (execution : Tape × World)
    (failed : PrivateCoinJointPcsLedger.Pcs HelperMemory SourceMemory code publicData privateData dummy left source origin
      helperRadius sourceRadius execution) :
    PrivateCoinJointPcsLedger.Pcs HelperMemory SourceMemory code publicData privateData dummy right source origin
      helperRadius sourceRadius execution := by
  obtain ⟨fuel,hash | helper | source⟩ := failed
  · exact ⟨fuel,Or.inl hash⟩
  · exact ⟨fuel,Or.inr (Or.inl (single HelperMemory dummy left right parameters profile helperRadius _ _ _ execution.2 helper))⟩
  · exact ⟨fuel,Or.inr (Or.inr source)⟩

end
end FormalProof4FHE.HasteBoots.OpeningLifetimeAnchorTransport
