module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalBatchCaller
public import FormalProof4FHE.HasteBoots.ProgramStreamReadCoverage
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ConstructedGoldClassicalStandardEntry (Context)
open ConstructedGoldPbsExternalSetup (Key Packet setup)
open NativeTranscript (Observation)
open InputIndexedOracle (Input World)
open PrivateCoinReplay (Tape)
open OracleProgram (Program run runPrefix Request)
noncomputable section

private def observedRequest : Observation → Request
  | .start input => .start input
  | .output input offset values => .read input offset values.length
  | .hash input _ => .hash input

private theorem next_from_log {A : Type} (program : Program A) (w : World) (k : ℕ) :
    CausalSeedExposure.request OracleProgramMachine.step (runPrefix k program w).run.1 =
      ((run program w).run.2[k]?).map observedRequest := by
  induction program generalizing k with
  | pure v => cases k <;> rfl
  | start input next ih => cases k with
    | zero => rfl
    | succ k => exact ih k
  | read input offset count next ih => cases k with
    | zero =>
      change some (Request.read input offset count) = some (.read input offset (InputIndexedOracle.bytes w input offset count).length)
      rw [InputIndexedOracle.bytes_length]
    | succ k => exact ih _ k
  | hash input next ih => cases k with
    | zero => rfl
    | succ k => exact ih _ k

variable {M : Type} (ctx : Context M) (key : Key) (decode : Input → Option (Packet M)) (a : Machine)

/-- Resolve a raw observation of the full service history to the tick and
primitive that issued it. Both the pending request and its complete preceding
log are preserved. -/
private theorem locate (e : Tape × World) (horizon pos : ℕ) (entry : Observation)
    (found : (history ctx.bundle (setup ctx key decode) a e horizon)[pos]? = some entry)
    (outside : entry ∉ (run (setup ctx key decode) e.2).run.2) :
    ∃ n < horizon, ∃ k, (batchPacket ctx key decode a e n k).2 =
      (history ctx.bundle (setup ctx key decode) a e horizon).take pos ∧
      CausalSeedExposure.request OracleProgramMachine.step (batchPacket ctx key decode a e n k).1 = some (observedRequest entry) := by
  let pre := setup ctx key decode
  induction horizon with
  | zero =>
    have h : history ctx.bundle pre a e 0 = (run pre e.2).run.2 := by
      simp only [history,prefixProgram,OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
    exact False.elim (outside (List.mem_of_getElem? (h ▸ found)))
  | succ n ih =>
    let prior := history ctx.bundle pre a e n
    let old := (run (prefixProgram ctx.bundle pre a e.1 n) e.2).run.1
    let prog := advanceProgram ctx.bundle old.1 a e.1 old.2
    let current := (run prog e.2).run.2
    have append : history ctx.bundle pre a e (n+1) = prior ++ current := by
      simp only [history,prefixProgram,OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
      rfl
    rw [append] at found ⊢
    by_cases earlier : pos < prior.length
    · rw [List.getElem?_append_left earlier] at found
      obtain ⟨i,before,k,log,req⟩ := ih found
      exact ⟨i,by omega,k,by simpa [List.take_append, Nat.sub_eq_zero_of_le earlier.le] using log,req⟩
    · have le : prior.length ≤ pos := by omega
      let k := pos - prior.length
      rw [List.getElem?_append_right le] at found
      refine ⟨n,by omega,k,?_,?_⟩
      · change prior ++ (runPrefix k prog e.2).run.2 = (prior ++ current).take pos
        rw [ReceiptProgramObservation.history,List.take_append,List.take_of_length_le le]
      · change CausalSeedExposure.request OracleProgramMachine.step (runPrefix k prog e.2).run.1 = _
        rw [next_from_log]
        exact congrArg (Option.map observedRequest) found

/-- A first SHAKE read from any finite external execution has a concrete
tick and primitive depth before that horizon. Setup contributes only hashes. -/
theorem first_read_origin (e : Tape × World) (horizon pos : ℕ) (input : Input)
    (first : CausalStreamExposure.firstRead OracleProgramMachine.step
      (runPrefix pos (prefixProgram ctx.bundle (setup ctx key decode) a e.1 horizon) e.2).run = some input) :
    ∃ n < horizon, ∃ k, (batchPacket ctx key decode a e n k).2 =
      (runPrefix pos (prefixProgram ctx.bundle (setup ctx key decode) a e.1 horizon) e.2).run.2 ∧
      CausalStreamExposure.firstRead OracleProgramMachine.step (batchPacket ctx key decode a e n k) = some input := by
  let pre := setup ctx key decode
  let prog := prefixProgram ctx.bundle pre a e.1 horizon
  obtain ⟨read,eqn⟩ := ProgramStreamReadCoverage.first prog e.2 pos input first
  let bytes := InputIndexedOracle.bytes e.2 input read.offset read.count
  have positive : 0 < bytes.length := by simpa only [bytes,InputIndexedOracle.bytes_length] using read.positive
  have outside : Observation.output input read.offset bytes ∉ (run pre e.2).run.2 := by
    intro inSetup
    have hit : CausalStreamExposure.seen (run pre e.2).run.2 input = true :=
      List.any_eq_true.mpr ⟨_,inSetup,by simp [CausalStreamExposure.touches,positive]⟩
    rw [ConstructedGoldPbsExternalSetup.setup_stream_unseen ctx key decode e.2 input] at hit
    contradiction
  obtain ⟨n,early,k,log,req⟩ := locate ctx key decode a e horizon read.position _ read.outputAt outside
  have same : (batchPacket ctx key decode a e n k).2 = (runPrefix read.position prog e.2).run.2 := log.trans read.history.symm
  refine ⟨n,early,k,eqn ▸ same,?_⟩
  simp only [CausalStreamExposure.firstRead,req,observedRequest,same,read.fresh,InputIndexedOracle.bytes_length,read.positive,and_self,ite_true]

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
