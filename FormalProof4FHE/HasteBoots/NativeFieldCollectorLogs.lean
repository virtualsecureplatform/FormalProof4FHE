module
public import FormalProof4FHE.HasteBoots.NativeFieldVectorLaw
public import FormalProof4FHE.HasteBoots.NativePrimeReadExposure
public import FormalProof4FHE.HasteBoots.ProgramFirstStreamRead
@[expose] public section

/-! Exact generic native coefficient-collector origins, including every
rejected candidate and actual read observation. Resumption accumulates the
same reader's candidate budget; no new sampler or retry cap is introduced. -/
namespace FormalProof4FHE.HasteBoots.NativeFieldCollectorLogs
open NativeTranscript (FieldPhase Observation)
open NativeFieldVector (State)
open InputIndexedOracle (World)
noncomputable section

def Source (p : ℕ) (phase : FieldPhase) (count : ℕ) (field : State) (world : World) (history : List Observation) : Prop :=
  ∃ budget, (NativeFieldVector.execute p budget (NativeFieldVector.initial phase count) world).1 = field ∧
    (NativeFieldVector.execute p budget (NativeFieldVector.initial phase count) world).2.Sublist history

theorem mono {p count : ℕ} {phase : FieldPhase} {field : State} {world : World} {before after : List Observation}
    (source : Source p phase count field world before) (included : before.Sublist after) :
    Source p phase count field world after := by
  obtain ⟨budget,state,logs⟩ := source
  exact ⟨budget,state,logs.trans included⟩

theorem initial (p : ℕ) (phase : FieldPhase) (count : ℕ) (world : World) (history : List Observation) :
    Source p phase count (NativeFieldVector.initial phase count) world history := ⟨0,rfl,List.nil_sublist _⟩

theorem collect (p fuel count : ℕ) (phase : FieldPhase) (field : State) (world : World) (history : List Observation)
    (source : Source p phase count field world history) :
    Source p phase count (NativeFieldVector.execute p fuel field world).1 world
      (history++(NativeFieldVector.execute p fuel field world).2) := by
  obtain ⟨budget,state,logs⟩ := source
  refine ⟨budget+fuel,?_,?_⟩
  · rw [NativeFieldVector.execute_add]
    dsimp only
    rw [state]
  · rw [NativeFieldVector.execute_add]
    dsimp only
    rw [state]
    exact List.Sublist.append logs (List.Sublist.refl _)

theorem drive (p fuel count : ℕ) (phase : FieldPhase) (field : State) (world : World) (history : List Observation)
    (source : Source p phase count field world history) :
    Source p phase count (NativeFieldVector.stateOf (NativeFieldVector.driveExecute p fuel field world).1) world
      (history++(NativeFieldVector.driveExecute p fuel field world).2) := by
  simp only [NativeFieldVector.driveExecute,NativeFieldVector.finish_state]
  exact mono (collect p fuel count phase field world history source) (by
    rw [←List.append_assoc]
    exact List.sublist_append_left _ _)

theorem values {p count : ℕ} {phase : FieldPhase} {field : State} {world : World} {history : List Observation}
    (source : Source p phase count field world history) (complete : field.remaining = 0) :
    ∃ budget, NativeFieldVectorLaw.values p budget count phase world =
      some (fun index : Fin count => (field.values[index.val]?.getD 0 : ZMod p)) := by
  obtain ⟨budget,state,_⟩ := source
  refine ⟨budget,?_⟩
  unfold NativeFieldVectorLaw.values
  rw [state]
  simp only [NativeFieldVectorValues.project,complete,ite_true,Nat.zero_add]

theorem first {A : Type} {p count : ℕ} {phase : FieldPhase} {field : State} {world : World}
    (program : OracleProgram.Program A)
    (source : Source p phase count field world (OracleProgram.run program world).run.2)
    (complete : field.remaining = 0) (positive : count ≠ 0) (valid : 1 < p) :
    Nonempty (ProgramFirstStreamRead.First program world phase.pending.input) := by
  obtain ⟨budget,state,logs⟩ := source
  cases budget with
  | zero =>
      have size := congrArg NativeFieldVector.State.remaining state
      change count = field.remaining at size
      omega
  | succ budget =>
      have read := NativePrimeReadExposure.collect_read p budget (NativeFieldVector.initial phase count) world positive
      apply ProgramFirstStreamRead.of_output program world _ phase.consumed.length _ _ (logs.subset read)
      rw [←List.length_pos_iff,InputIndexedOracle.bytes_length]
      exact CanonicalByteSampler.byteCount_positive p valid

end
end FormalProof4FHE.HasteBoots.NativeFieldCollectorLogs
