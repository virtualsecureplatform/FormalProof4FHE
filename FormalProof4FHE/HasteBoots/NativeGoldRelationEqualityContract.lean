module
public import FormalProof4FHE.HasteBoots.NativeGoldRelationAccepted
public import FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityDetection
@[expose] public section

/-! Equality-draw origin and missed-slice witnesses at acceptance of the
actual canonical relation caller, using its prepared parent and same world. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldRelationEqualityContract
open NativeGoldRelationVerification
open NativeGoldRelationPreflight (Prepared)
open NativeGoldSingleZeroVerifier (Machine)
open NativeGoldPackedZeroVerifier (Subclaim)
open NativeGoldPcsWire (Query)
open NativeTranscript (Transcript)
open InputIndexedOracle (World)
open OracleProgram (run)

theorem data {Memory : Type} (ctx : Context) (choose : NativeGoldPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (prepared : Prepared) (machine : Machine) (claim : Subclaim) (query : Query) (parent : Transcript)
    (progress : NativeGoldRelationOpenings.Progress Memory)
    (executed : (run (program ctx choose memory) world).run.1 = .verification prepared machine claim query parent (.done progress)) :
    ∃ draw points, NativeGoldSingleEqualityData.Facts world prepared.parent ctx.shape machine.inner draw points := by
  obtain ⟨_,_,machineAt,finished,_,_,_⟩ := program_origin ctx choose memory world prepared machine claim query parent _ executed
  have complete : (NativeGoldSingleZeroVerifier.execute ctx.shape ctx.proof.zero ctx.zeroFuel
      (NativeGoldSingleZeroVerifier.initial prepared.parent ctx.shape ctx.proof.zero) world).1.inner.control = .finished [claim] := by
    rw [←machineAt]; exact finished
  have origin := NativeGoldSingleEqualityData.initialized prepared.parent ctx.shape ctx.proof.zero ctx.zeroFuel world [claim] complete
  rw [←machineAt] at origin
  exact origin

theorem detection {Memory : Type} (ctx : Context) (choose : NativeGoldPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (prepared : Prepared) (machine : Machine) (claim : Subclaim) (query : Query) (parent : Transcript)
    (progress : NativeGoldRelationOpenings.Progress Memory)
    (executed : (run (program ctx choose memory) world).run.1 = .verification prepared machine claim query parent (.done progress)) :
    ∃ info, NativeGoldPackedZeroPreflight.metadata ctx.shape = some info ∧ ∃ admitted : NativeGoldPackedShape.Admitted ctx.shape,
      ∃ draw points, ∃ facts : NativeGoldSingleEqualityData.Facts world prepared.parent ctx.shape machine.inner draw points,
        NativeGoldSingleEqualityDetection.Miss ctx.shape admitted points facts.count facts.widths := by
  obtain ⟨_,_,machineAt,finished,_,_,_⟩ := program_origin ctx choose memory world prepared machine claim query parent _ executed
  have complete : (NativeGoldSingleZeroVerifier.execute ctx.shape ctx.proof.zero ctx.zeroFuel
      (NativeGoldSingleZeroVerifier.initial prepared.parent ctx.shape ctx.proof.zero) world).1.inner.control = .finished [claim] := by
    rw [←machineAt]; exact finished
  have origin := NativeGoldSingleEqualityDetection.initialized prepared.parent ctx.shape ctx.proof.zero ctx.zeroFuel world [claim] complete
  rw [←machineAt] at origin
  exact origin

end FormalProof4FHE.HasteBoots.NativeGoldRelationEqualityContract
