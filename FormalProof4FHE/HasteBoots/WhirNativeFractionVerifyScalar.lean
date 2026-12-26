module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionVerifyMeter
import all Init.Data.String.Defs

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionVerifyScalar
open InputIndexedOracle (Input World bytes)
open NativeTranscript (Observation utf8)
open NativeRootMessage (Digest)
open NativeFields (goldilocksModulus)
open WhirHonestNativeReplies (bytesOf)
open WhirNativeFractionMeter (Log starts input absorbed rate blocks answers Allowed Valid Traffic)
open WhirNativeFractionWords (Words counts collected)
open WhirNativeFractionScalar (response closed keySize)
open WhirForkExecution (scalar)
open WhirGoldFour (K)
open NativeFieldVector (initial execute finishExecute)
open WhirRowSearch (streamKey source)
open WhirSharedMachine (shared)
noncomputable section

open WhirNativeFractionVerifyMeter (ScalarCharge full partialCharge)
theorem scalarPrice {pr : Digest} {tag pre : Input} {v : Option (Input × K)} {w : World}
    {log : Log} (h : (OracleProgram.run (scalar pr 9 tag pre) (shared w)).run = (v,log)) :
    ScalarCharge log (pre.length + tag.length) := by
  let st := initial (source pr tag pre) 4
  let s := execute goldilocksModulus 9 st (shared w)
  have run : (OracleProgram.run
      (TypedFieldRequest.extension goldilocksModulus 4 7 9 ⟨pre,pr⟩ .scalar tag 1)
      (shared w)).run =
      ((finishExecute (shared w) s.1).1,.start (streamKey pr tag pre) ::
        (s.2 ++ (finishExecute (shared w) s.1).2)) := by
    rw [TypedFieldRequest.extension,NativeExtensionRequest.request,NativeFieldVector.run_request]
    rfl
  obtain ⟨words,hi,low,len⟩ := collected 9 st (shared w)
  change Words s.2 at words
  change 4 ≤ s.1.remaining + s.2.length at low
  change s.1.phase.consumed.length = 0 + 8*s.2.length at len
  rw [scalar,OracleProgram.run_bind,ObservationReplay.run_bind,run] at h
  by_cases done : s.1.remaining = 0
  · let key := utf8 "HasteBoots consumed field bytes v1" ++ s.1.phase.consumed
    have close : (NativeTranscript.finishField (shared w) s.1.phase).run.2 =
        response (shared w) key := by
      simp only [NativeTranscript.finishField,NativeTranscript.receipt,NativeTranscript.query,
        ObservationReplay.run_bind,WriterT.run_mk,CanonicalTranscriptSampler.run_pure,
        List.append_nil]
      rfl
    have eq : log = .start (streamKey pr tag pre) :: (s.2 ++ response (shared w) key) := by
      simp only [finishExecute,ite_eq_left done,WhirForkExecution.guard] at h
      split at h <;> simpa only [close,OracleProgram.run,WriterT.run_mk,List.append_nil,
        CanonicalTranscriptSampler.run_pure] using (congrArg Prod.snd h).symm
    have k : key.length = 34 + 8*s.2.length := by
      rw [show key = _ ++ s.1.phase.consumed from rfl,List.length_append,len,Nat.zero_add]
      rfl
    rw [eq]
    have charged := closed (shared w) (streamKey pr tag pre) key words (by omega) hi k
    rw [keySize] at charged
    exact full charged
  · have e : log = .start (streamKey pr tag pre) :: s.2 := by
      simp only [finishExecute,ite_eq_right done] at h
      simpa only [OracleProgram.run,WriterT.run_mk,List.append_nil,
        CanonicalTranscriptSampler.run_pure] using (congrArg Prod.snd h).symm
    rw [e]
    exact partialCharge _ words hi (keySize pr tag pre)

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionVerifyScalar
