module
public import FormalProof4FHE.HasteBoots.HayateJointNativePrefix

@[expose] public section
/-! The pending projected claim uses the point returned
by the scalar loop and the actual child transcript before the seed. -/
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


def supplied : Vec Sextic :=
  ⟨a.answers,by rw [← a.rounds.length.1]; exact pf.rounds.property⟩

def pending (width : r = w.val+1) : Vectors.Pending p.count w where
  ctx := u.ctx
  commitments := p.layout.commit
  counts := p.layout.rows
  total := p.size.trans width
  point := a.supplied
  pre := frames a.beforeSeed.input

theorem supplied_eq (v : Valid u pf) (ok : a.safe coins) :
    a.supplied = rawPoint v coins := Subtype.ext (a.point_bytes v ok)

theorem size (v : Valid u pf) : a.supplied.val.length = dimension p.layout.lift :=
  a.rounds.length.1.symm.trans v.rounds

theorem packet (v : Valid u pf) (ok : Fits u pf) :
    tracks Seed.layoutLabel (layoutBytes u).toList a.beforeSeed := by
  rw [← layouts (pf := pf)]
  exact (a.reached v ok (by unfold CleanLabel; decide +kernel) (by decide +kernel)).1

theorem decoded_seed (v : Valid u pf) (ok : Fits u pf) :
    decoded a.beforeSeed.input := (a.packet v ok).1

theorem actual_key (width : r = w.val+1) (v : Valid u pf) (ok : Fits u pf) :
    let d := a.pending width
    Seed.key d.pre (Vectors.payload d pf) =
      NativeTranscript.requestInput (appendBytes a.beforeSeed (utf8 Seed.claimsLabel)
        (Seed.payload.encode (Vectors.payload d pf))) (utf8 Seed.seedLabel) 64 := by
  dsimp only
  rw [Seed.key_input _ _ a.beforeSeed.profile]
  have eq : (⟨TranscriptFrame.encodeMany (a.pending width).pre,a.beforeSeed.profile⟩ :
      Transcript) = a.beforeSeed := by
    change (⟨TranscriptFrame.encodeMany (frames a.beforeSeed.input),_⟩ : Transcript) = _
    rw [(a.decoded_seed v ok).exact]
  rw [eq]

end Path

end NativeBatch

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
