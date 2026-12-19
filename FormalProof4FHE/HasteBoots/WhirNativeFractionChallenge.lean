module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionExtensionCode

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionChallenge
open InputIndexedOracle (World Input Byte bytes sha512)
open NativeTranscript (Transcript Observation utf8 absorb requestInput challengeBytes)
open NativeRootMessage (Digest)
open WhirSharedMachine (shared)
open WhirJointQueries (Seed Nonce seedPhase powInput afterNonce)
open WhirGroundQueries (seedProgram find nonce mine answer)
open WhirMachinePrefixes (powPass)
open WhirPowRetries (cycle)
open WhirConcreteV13Profile (profile)
open WhirHonestMining (win cap winner)
open WhirHonestLoop (Run)
open WhirProofRounds (request)
open WhirNativeFractionMeter (Log)
open OracleProgram (Program)
open TranscriptFrame (littleEndian)
open scoped Classical
noncomputable section

def asked (w : World) (tr : Transcript) (tag : Input) (n : ℕ) : Log :=
  let pending := requestInput tr tag n
  [.start pending,.output pending 0 (bytes w pending 0 n)]

theorem challenge (w : World) (tr : Transcript) (tag : Input) (n : ℕ) :
    Run w (request (NativeTranscriptProgram.challengeBytes tr tag n))
      (challengeBytes w tr tag n).run.1 (asked w tr tag n) := by
  rfl

theorem pendingSize (tr : Transcript) (tag : Input) (n : ℕ) :
    (requestInput tr tag n).length = tr.input.length + 25 + tag.length := by
  simp only [requestInput,absorb,TranscriptFrame.encode,TranscriptFrame.sized,
    List.length_append,List.length_cons,TranscriptFrame.littleEndian_length]
  omega

theorem outputSize (w : World) (tr : Transcript) (tag : Input) (n : ℕ) :
    (challengeBytes w tr tag n).run.1.1.length = n :=
  List.length_ofFn

theorem postSize (w : World) (tr : Transcript) (tag : Input) (n : ℕ) :
    (challengeBytes w tr tag n).run.1.2.input.length = tr.input.length + 42 + 2*tag.length + n := by
  let x := (challengeBytes w tr tag n).run.1.1
  change ((requestInput tr tag n) ++ TranscriptFrame.encode ⟨3,tag,x⟩).length = _
  have l : x.length = n := outputSize _ _ _ _
  simp only [TranscriptFrame.encode,TranscriptFrame.sized,List.length_append,List.length_cons,
    TranscriptFrame.littleEndian_length,pendingSize,l]
  omega

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionChallenge
