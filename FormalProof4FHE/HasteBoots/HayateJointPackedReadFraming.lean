module
public import FormalProof4FHE.HasteBoots.HayateJointPackedReadRecorded

@[expose] public section
/-! The seed request, fork request and child finish always fall on the digest side of the byte partition. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open NativeFields HayateDesign
open NativeRootMessage (Digest)
open Wire (Bytes)
open Wire.Replay
open PublicCoin (Response)
open InputIndexedOracle (World Byte law shake)
open HayateAverage (mean)
open HayateWave (mass cut)
open MeasureTheory
open Circuit.Replay
open HayateWide.Reversible (run probability)
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024

namespace ByteOracle.Xof
variable {L n q k dense : ℕ} {m : Rotation k} {s : Key k}
    {R : Type} [Fintype R] [DecidableEq R]
open Circuit.Replay (PacketAt)
open WhirTableSlots (Tables)
open HayateConsistency (Log agrees)
open HayatePayload (Stream)
variable {a : Setup} {i : Fin 6} {goal : Circuit.Statement k → Prop} {role : Spec i k goal}



namespace Deferred

variable {main : Bool} {task : Spec (Vectors.index main) k goal}

open Submitted (hits)
open NativeBatch.Engine

namespace Packed
open Notice (RoleReader Execution)
open Notice.Headers (Session)
open NativeBatch
open NativeBatch.Engine.Context (scanner)
open HayateLocations (Version)
open HayatePublicClaim (normal)
variable {pk : HayateStatementWords.Key} {w : World} {z : Output L R}
    {claim : Circuit.Statement k} {xs : Stream} {bs bs' : Bytes}
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

open HayateWide (Reads)
open Filter
open Single (Extra)
namespace Adaptive
variable {D E U V : Type} {d n j t : ℕ} {w : World}

open Wire (Column leaf leaf_length)
open Wire.Registry (shakeInput)
open NativeTranscript (utf8)
namespace Range
variable {x : Bytes} {H : Wire.Hash}

open NativeTranscript (Transcript absorb)
open TranscriptFrame (lengthLimit)
variable {r : ℕ} {p : HayateReadRows.Plan r} {u : NativeBatch.Input p}
    {pf : Vectors.Proof} {parent : Transcript}

theorem framed_key (dec : HayateParent.decoded x) (other : ¬ByteOracle.framed x) (len : fits L x) :
    ∃ i, enc L i = x :=
  (on_hash _).mpr ⟨len,other,fun d eq => frame_ne _ d (dec.exact.trans eq)⟩

theorem fork (h : HayateDomains.framed parent) (ok : NativeBatch.Fits u pf)
    (len : fits L (Path.forkKey u parent).input) :
    writable L [(Path.forkKey u parent).input] := by
  intro y hy
  rw [List.mem_singleton.mp hy]
  have pre : HayateDomains.framed (parentStep u parent) :=
    HayateDomains.append h (by decide +kernel) ok.claims
  have dec := (Path.parent_messages ok (HayateParent.decoded.of h.2.choose_spec).1).1
  exact framed_key dec (fun bad => HayateDomains.seed pre
    (name := utf8 NativeBatch.label) (value := utf8 contextLabel)
    (by decide +kernel) (by decide +kernel) bad.1) len

variable (b : Path w u pf parent) (ok : NativeBatch.Fits u pf)
    (small : (Seed.payload.encode b.data).length < lengthLimit)
include ok small

theorem seed (len : fits L b.key) : ∃ i, enc L i = b.key := by
  have prior := (b.via ok).close.head.decoded_input
  have step : HayateParent.decoded (Link.prior b.beforeSeed b.data).input :=
    (HayateParent.next (k := 1) (label := utf8 Seed.claimsLabel)
      (value := Seed.payload.encode b.data) prior
      ⟨by change (utf8 Seed.claimsLabel).length < _;decide +kernel,small⟩).1
  have valid : TranscriptFrame.Valid Seed.requestFrame := by unfold TranscriptFrame.Valid;decide +kernel
  exact framed_key (HayateParent.next step valid).1 (b.hidden ok small) len

theorem closing (digest : Digest) (len : fits L (b.finishKey digest)) :
    writable L [b.finishKey digest] := by
  intro y hy
  rw [List.mem_singleton.mp hy]
  have posted : Lineage w (parentStep u parent)
      (b.requests.map Prod.fst ++ [b.key]) (Link.posted b.child digest) :=
    ((b.via ok).close.seeded b.data small).message
      (by decide +kernel) (by rw [List.length_ofFn];decide)
  have frame : HayateDomains.framed (Link.posted b.child digest) := by
    refine ⟨?_,_,posted.head.decoded_input⟩
    obtain ⟨_,_,eq⟩ := posted.head
    rw [eq]
    rfl
  have dec : HayateParent.decoded (b.finishKey digest) :=
    (HayateParent.next (k := 2) (label := utf8 "classical child finish")
      (value := TranscriptFrame.littleEndian 8 64) posted.head.decoded_input
      ⟨by decide +kernel,by rw [TranscriptFrame.littleEndian_length];decide⟩).1
  exact framed_key dec (fun bad => HayateDomains.finish frame bad.1) len

end Range

end Adaptive

end Packed

end Deferred
end ByteOracle.Xof

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
