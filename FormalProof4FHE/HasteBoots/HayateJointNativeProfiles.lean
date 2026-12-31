module
public import FormalProof4FHE.HasteBoots.HayateJointNativeLink

@[expose] public section
/-! The child retains the owner's profile from the
fork through the seed response, including the variable-length loop. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open HayateDesign NativeFields
open HayateGoldSix (K)
open NativeRootMessage (Digest)
open Wire Wire.Replay
open HayateDeferredBytes (Layout Evaluations Transforms)
open HayatePayload (Stream)
open HayateStagePrefix (Size)
open HayateDeferredStages (stages)
open HayateDeferredParser (dimension)
open HayateDeferredLayout (Source)
open HayateProfiles (Tape)
open WhirProofBytes (Vec)
set_option maxRecDepth 36000
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1024

namespace NativeBatch

variable {r t d n i : ℕ} {w : Fin 1024} {lift : Bool} {p : HayateReadRows.Plan r}
    {pf : Vectors.Proof}

open InputIndexedOracle (World)
open NativeTranscript (Transcript utf8 finishField)
open HayateRustChannel (Reader reply prompted request)
open HayateReply (Available)
open HayateQuantumFold (scalar)
open NativeFieldVector (State)
open HayateRustBatch (channel gamma rho variableAt)
variable {W : World} {s t' : Transcript} {as : List Sextic}
    {xs : List Reader} {j : ℕ} {ps : List (Sextic × Sextic)}

open NativeTranscript (forkChild appendBytes absorb)
open HayateParent (decoded)
open HayateHistory (frames)
open HayateRustFrames (CleanLabel values)
open HayatePayload (fields message)
open HayateTypedInput (suffix)
open TranscriptFrame (Frame lengthLimit decodeAll)
variable {name : String} {old : List Bytes} {u : Input p}


open HayateDeferredBytes (statement layout ntt evaluations)
open NativePrefixCodec (fixed)
variable {parent : Transcript}

variable {coins : Fin (dim p+2) → HayateProfiles.Tape}

namespace Path
variable (a : Path W u pf parent)


theorem sample_profile {z : State} {l : String} (read : sample W s l = some z) :
    (resumeAt W z).profile = s.profile := by
  unfold resumeAt
  rw [HayateRustFrames.received (HayateTypedInput.prepare s .extension)
    (a := utf8 l) (n := 6) read]
  rfl

theorem batch_profile (run : HayateRustBatch.Batch W j s ps as t' xs) :
    t'.profile = s.profile := by
  induction run with
  | nil => rfl
  | @cons i s ps as t xs p z read tail ih =>
    exact ih.trans (sample_profile (s := HayateRustChannel.offered s channel i p)
      (l := channel.alpha) read)

theorem write_profile (l : String) (b : Option Bytes) : (writeIf s l b).profile = s.profile := by
  cases b <;> rfl

theorem issued_profile :
    (issued W u pf parent).profile = (beginAt W u parent).1.profile := by
  unfold issued prepare
  dsimp only
  rw [write_profile,write_profile,write_profile]
  rfl

theorem seed_profile (data : Seed.Payload) :
    (beginAt W u parent).1.profile = (Link.seeded W a.beforeSeed data).profile := by
  change _ = a.beforeSeed.profile
  rw [batch_profile a.rounds,sample_profile a.rs,sample_profile a.gs,issued_profile]

end Path

end NativeBatch

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
