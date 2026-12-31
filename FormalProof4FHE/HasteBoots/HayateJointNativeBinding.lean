module
public import FormalProof4FHE.HasteBoots.HayateJointNativeProfiles
public import FormalProof4FHE.HasteBoots.HayateJointNativeFinish

@[expose] public section
/-! The actual directory and target bytes and the point
returned by the child form the key used in the joint verifier.
The child returned by this seed operation remains linked. -/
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


def owner (W : World) (u : Input p) (parent : Transcript) := (beginAt W u parent).1

def data : Seed.Payload :=
  (pf.directory.trees,pf.directory.slots,pf.directory.sizes,a.supplied,pf.targets)

def key := Link.input a.beforeSeed a.data

def child := Link.seeded W a.beforeSeed a.data

def closed (endDigest : Digest) := Link.linked W (owner W u parent) a.child endDigest

theorem key_eq (v : Valid u pf) (ok : Fits u pf) (width : r = w.val+1) :
    a.key = Seed.key (a.pending width).pre (Vectors.payload (a.pending width) pf) :=
  (a.actual_key width v ok).symm

theorem seed_execution :
    Link.runSeed W (owner W u parent) a.beforeSeed pf.directory a.supplied pf.targets =
      .returned (.custom (.digest (Single.Xof.hash W a.key))) (.seeded a.key a.child) :=
  Link.seed_eq ..

theorem finish_execution (result : Digest) :
    Link.runFinish W (owner W u parent) a.child result (owner W u parent) =
      .returned .absent (.linked (Link.finishInput a.child result)
        (a.closed result).1 (a.closed result).2) := by
  rw [Link.finish_eq,ite_eq_left ⟨rfl,a.seed_profile a.data⟩]
  rfl

end Path

end NativeBatch

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
