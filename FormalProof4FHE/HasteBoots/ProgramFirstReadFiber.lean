module
public import FormalProof4FHE.HasteBoots.ProgramSourceReadCut
@[expose] public section

/-! The actual first positive read transports across an equal native program
prefix, retaining its original position, offset, count and continuation.
The other world's output and history are derived from its actual run. -/
namespace FormalProof4FHE.HasteBoots.ProgramFirstReadFiber
open InputIndexedOracle (Input World)
open NativeTranscript (Observation)
open OracleProgram (Program run runPrefix)
noncomputable section

def transport {A : Type} {program : Program A} {world : World} {input : Input}
    (first : ProgramFirstStreamRead.First program world input) (other : World)
    (same : (runPrefix first.position program other).run = (runPrefix first.position program world).run) :
    ProgramFirstStreamRead.First program other input := by
  have active : (runPrefix first.position program other).run.1 = .inl (.read input first.offset first.count first.next) :=
    (congrArg Prod.fst same).trans first.active
  have history := congrArg Prod.snd same
  have length : (runPrefix first.position program other).run.2.length = first.position := by
    rw [history,first.history,List.length_take]
    obtain ⟨inside,_⟩ := List.getElem?_eq_some_iff.mp first.outputAt
    exact Nat.min_eq_left (Nat.le_of_lt inside)
  have assembled := congrArg (fun p : Program A => (run p other).run.2)
    (NativeProgramPrefix.take_resume first.position program)
  rw [OracleProgram.run_bind,ObservationReplay.run_bind,NativeProgramPrefix.take_run] at assembled
  change (runPrefix first.position program other).run.2 ++
    (run (NativeProgramPrefix.resume (runPrefix first.position program other).run.1) other).run.2 =
      (run program other).run.2 at assembled
  rw [active] at assembled
  have completed : (run program other).run.2 = (runPrefix first.position program other).run.2 ++
      Observation.output input first.offset (InputIndexedOracle.bytes other input first.offset first.count) ::
        (run (first.next (InputIndexedOracle.bytes other input first.offset first.count)) other).run.2 := assembled.symm
  refine ⟨first.position,first.offset,first.count,first.next,active,ReceiptProgramObservation.history _ _ _,?_,first.positive,?_⟩
  · rw [history]
    exact first.fresh
  · rw [completed,List.getElem?_append_right (by omega),length,Nat.sub_self]
    rfl

theorem position {A : Type} {program : Program A} {world : World} {input : Input}
    (first : ProgramFirstStreamRead.First program world input) (other : World)
    (same : (runPrefix first.position program other).run = (runPrefix first.position program world).run) :
    (transport first other same).position = first.position := rfl

theorem entries {A : Type} {program : Program A} {world : World} {input : Input}
    (first : ProgramFirstStreamRead.First program world input) (other : World)
    (same : (runPrefix first.position program other).run = (runPrefix first.position program world).run) :
    ProgramSourceReadCut.entries program (transport first other same).position other =
      ProgramSourceReadCut.entries program first.position world :=
  congrArg ProgramSourceReadCut.view same

end
end FormalProof4FHE.HasteBoots.ProgramFirstReadFiber
