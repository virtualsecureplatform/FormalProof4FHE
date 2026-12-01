module
public import FormalProof4FHE.HasteBoots.NativeGoldRelationAccepted
public import FormalProof4FHE.HasteBoots.NativeGoldSingleRoundHealing
@[expose] public section

/-! Polynomial round and healing contracts at acceptance of the actual
protocol-12 canonical relation caller. Both the selected round and its
initialized single execution are recovered from that same caller run. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldRelationRoundContract
open NativeGoldRelationVerification
open NativeGoldRelationPreflight (Prepared)
open NativeGoldSingleZeroVerifier (Machine)
open NativeGoldPackedZeroVerifier (Subclaim CompletedRound)
open NativeGoldPcsWire (Query)
open NativeTranscript (Transcript)
open InputIndexedOracle (World)
open OracleProgram (run)

theorem round {Memory : Type} (ctx : Context) (choose : NativeGoldPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (prepared : Prepared) (machine : Machine) (claim : Subclaim) (query : Query) (parent : Transcript)
    (progress : NativeGoldRelationOpenings.Progress Memory)
    (executed : (run (program ctx choose memory) world).run.1 = .verification prepared machine claim query parent (.done progress))
    (position : ℕ) (entry : CompletedRound) (found : machine.inner.rounds[position]? = some entry) :
    ∃ info, NativeGoldPackedZeroPreflight.metadata ctx.shape = some info ∧
      ∃ admitted : NativeGoldPackedShape.Admitted ctx.shape,
        NativeGoldSingleRoundMeaning.Contract world ctx.shape ctx.proof.zero position entry info admitted := by
  obtain ⟨_,_,machineAt,finished,_,_,_⟩ := program_origin ctx choose memory world prepared machine claim query parent _ executed
  have complete : (NativeGoldSingleZeroVerifier.execute ctx.shape ctx.proof.zero ctx.zeroFuel
      (NativeGoldSingleZeroVerifier.initial prepared.parent ctx.shape ctx.proof.zero) world).1.inner.control = .finished [claim] := by
    rw [←machineAt]; exact finished
  have actual : (NativeGoldSingleZeroVerifier.execute ctx.shape ctx.proof.zero ctx.zeroFuel
      (NativeGoldSingleZeroVerifier.initial prepared.parent ctx.shape ctx.proof.zero) world).1.inner.rounds[position]? = some entry := by
    rw [←machineAt]; exact found
  exact NativeGoldSingleRoundMeaning.initialized prepared.parent ctx.shape ctx.proof.zero ctx.zeroFuel world [claim] complete position entry actual

theorem healing {Suffix Memory : Type} [Fintype Suffix] (ctx : Context) (choose : NativeGoldPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (prepared : Prepared) (machine : Machine) (claim : Subclaim) (query : Query) (parent : Transcript)
    (progress : NativeGoldRelationOpenings.Progress Memory)
    (executed : (run (program ctx choose memory) world).run.1 = .verification prepared machine claim query parent (.done progress))
    (position : ℕ) (entry : CompletedRound) (found : machine.inner.rounds[position]? = some entry) :
    ∃ info, NativeGoldPackedZeroPreflight.metadata ctx.shape = some info ∧
      ∃ admitted : NativeGoldPackedShape.Admitted ctx.shape,
        NativeGoldSingleRoundMeaning.Contract world ctx.shape ctx.proof.zero position entry info admitted ∧
        ∃ message prior next, ∃ facts : NativeGoldSingleRoundData.Facts ctx.shape ctx.proof.zero position entry message prior next,
          ∃ messageSize : message.val.length = info.tailDegree+1,
            NativeGoldSingleRoundHealing.Recovery (Suffix := Suffix) ctx.shape ctx.proof.zero position entry info admitted message prior next facts messageSize := by
  obtain ⟨_,_,machineAt,finished,_,_,_⟩ := program_origin ctx choose memory world prepared machine claim query parent _ executed
  have complete : (NativeGoldSingleZeroVerifier.execute ctx.shape ctx.proof.zero ctx.zeroFuel
      (NativeGoldSingleZeroVerifier.initial prepared.parent ctx.shape ctx.proof.zero) world).1.inner.control = .finished [claim] := by
    rw [←machineAt]; exact finished
  have actual : (NativeGoldSingleZeroVerifier.execute ctx.shape ctx.proof.zero ctx.zeroFuel
      (NativeGoldSingleZeroVerifier.initial prepared.parent ctx.shape ctx.proof.zero) world).1.inner.rounds[position]? = some entry := by
    rw [←machineAt]; exact found
  exact NativeGoldSingleRoundHealing.initialized prepared.parent ctx.shape ctx.proof.zero ctx.zeroFuel world [claim] complete position entry actual

end FormalProof4FHE.HasteBoots.NativeGoldRelationRoundContract
