module
public import FormalProof4FHE.HasteBoots.NativeGoldRelationAccepted
public import FormalProof4FHE.HasteBoots.NativeGoldSingleFirstHealing
public import FormalProof4FHE.HasteBoots.NativeGoldSingleFirstPublicEquality
@[expose] public section

/-! Special first-round contracts recovered at acceptance of the actual
canonical single relation caller, with its real machine and oracle world. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldRelationFirstContract
open NativeGoldRelationVerification
open NativeGoldRelationPreflight (Prepared)
open NativeGoldSingleZeroVerifier (Machine)
open NativeGoldPackedZeroVerifier (Subclaim)
open NativeGoldPcsWire (Query)
open NativeTranscript (Transcript)
open InputIndexedOracle (World)
open OracleProgram (run)

theorem first {Memory : Type} (ctx : Context) (choose : NativeGoldPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (prepared : Prepared) (machine : Machine) (claim : Subclaim) (query : Query) (parent : Transcript)
    (progress : NativeGoldRelationOpenings.Progress Memory)
    (executed : (run (program ctx choose memory) world).run.1 = .verification prepared machine claim query parent (.done progress)) :
    ∃ info, NativeGoldPackedZeroPreflight.metadata ctx.shape = some info ∧ ∃ admitted : NativeGoldPackedShape.Admitted ctx.shape,
      NativeGoldSingleFirstMeaning.Contract world ctx.shape ctx.proof.zero machine.inner info admitted := by
  obtain ⟨_,_,machineAt,finished,_,_,_⟩ := program_origin ctx choose memory world prepared machine claim query parent _ executed
  have complete : (NativeGoldSingleZeroVerifier.execute ctx.shape ctx.proof.zero ctx.zeroFuel
      (NativeGoldSingleZeroVerifier.initial prepared.parent ctx.shape ctx.proof.zero) world).1.inner.control = .finished [claim] := by
    rw [←machineAt]; exact finished
  have meaning := NativeGoldSingleFirstMeaning.initialized prepared.parent ctx.shape ctx.proof.zero ctx.zeroFuel world [claim] complete
  rw [←machineAt] at meaning
  exact meaning

theorem healing {Memory : Type} (ctx : Context) (choose : NativeGoldPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (prepared : Prepared) (machine : Machine) (claim : Subclaim) (query : Query) (parent : Transcript)
    (progress : NativeGoldRelationOpenings.Progress Memory)
    (executed : (run (program ctx choose memory) world).run.1 = .verification prepared machine claim query parent (.done progress)) :
    ∃ info, NativeGoldPackedZeroPreflight.metadata ctx.shape = some info ∧ ∃ admitted : NativeGoldPackedShape.Admitted ctx.shape,
      NativeGoldSingleFirstMeaning.Contract world ctx.shape ctx.proof.zero machine.inner info admitted ∧
      ∃ draw first initialClaim points,
        ∃ facts : NativeGoldSingleFirstData.Facts world ctx.shape ctx.proof.zero machine.inner draw first initialClaim points,
          ∃ (count : ctx.proof.zero.first.val.length = ctx.shape.width.val)
            (widths : ∀ message ∈ ctx.proof.zero.first.val, message.val.length = info.degree+1),
            NativeGoldSingleFirstHealing.SourceIdentity world ctx.shape ctx.proof.zero machine.inner admitted draw first initialClaim points facts ∧
            NativeGoldSingleFirstHealing.Recovery world ctx.shape ctx.proof.zero machine.inner info admitted draw first initialClaim points facts count widths := by
  obtain ⟨_,_,machineAt,finished,_,_,_⟩ := program_origin ctx choose memory world prepared machine claim query parent _ executed
  have complete : (NativeGoldSingleZeroVerifier.execute ctx.shape ctx.proof.zero ctx.zeroFuel
      (NativeGoldSingleZeroVerifier.initial prepared.parent ctx.shape ctx.proof.zero) world).1.inner.control = .finished [claim] := by
    rw [←machineAt]; exact finished
  have meaning := NativeGoldSingleFirstHealing.initialized prepared.parent ctx.shape ctx.proof.zero ctx.zeroFuel world [claim] complete
  dsimp only at meaning
  rw [←machineAt] at meaning
  exact meaning

theorem public_factor {Memory : Type} (ctx : Context) (choose : NativeGoldPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (prepared : Prepared) (machine : Machine) (claim : Subclaim) (query : Query) (parent : Transcript)
    (progress : NativeGoldRelationOpenings.Progress Memory)
    (executed : (run (program ctx choose memory) world).run.1 = .verification prepared machine claim query parent (.done progress)) :
    NativeGoldSingleFirstPublicEquality.Contract world ctx.shape ctx.proof.zero machine.inner claim := by
  obtain ⟨_,_,machineAt,finished,_,_,_⟩ := program_origin ctx choose memory world prepared machine claim query parent _ executed
  have complete : (NativeGoldSingleZeroVerifier.execute ctx.shape ctx.proof.zero ctx.zeroFuel
      (NativeGoldSingleZeroVerifier.initial prepared.parent ctx.shape ctx.proof.zero) world).1.inner.control = .finished [claim] := by
    rw [←machineAt]; exact finished
  have meaning := NativeGoldSingleFirstPublicEquality.initialized prepared.parent ctx.shape ctx.proof.zero ctx.zeroFuel world claim complete
  rw [←machineAt] at meaning
  exact meaning

end FormalProof4FHE.HasteBoots.NativeGoldRelationFirstContract
