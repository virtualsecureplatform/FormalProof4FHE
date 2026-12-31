module
public import FormalProof4FHE.HasteBoots.HayateJointEngineHashFunction

@[expose] public section
/-! Implement the two little-endian casts, the shape buffer, the loop iterator and the nested digest call used by group_digest and slot_digest. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open HayateDesign NativeFields
open HayateGoldSix (K)
open NativeRootMessage (Digest)
open HayateSwitch.Source
open Wire Wire.Replay
open InputIndexedOracle (World)
open NativeTranscript (Transcript utf8)
open HayateReadRows (Plan)
open HayateRustChannel (Reader reply)
open HayateRustBatch (channel)
open NativeFieldVector (State)
open HayateDeferredOrder (Stage Stages)
open WhirProofBytes (Vec)
open Library Library.Deferred
set_option maxRecDepth 36000
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 1024

namespace NativeBatch.Engine

variable {r n j cap : ℕ} {w : Fin 1024} {p : HayateReadRows.Plan r}
    {pf : Vectors.Proof} {u : Input p} {W : World} {s t parent : Transcript}
    {ps : List (Sextic × Sextic)} {xs : List Reader} {as : List Sextic}

open HayateRustUllbc
open TranscriptFrame (littleEndian)
open WhirMultiProof (Raw raw)
open InputIndexedOracle (Byte)
namespace DirectoryHash
variable (H : Wire.Hash)

def bundle : Machine Item Unit where
  globals := empty
  call id args m := match id,args with
    | 178,[.custom (.digest d)] => some ((pack (List.ofFn d)).cell,m)
    | 630,[.word n] => some ((pack (littleEndian 4 n)).cell,m)
    | 378,[.word n] => some ((pack (littleEndian 8 n)).cell,m)
    | 696,[x,y] => (call H x y).map fun d => (d,m)
    | 80,[.vector n _] => some (.word n,m)
    | 362,[.word _] => some ((pack []).cell,m)
    | 580,[.ptr i,x] => some (.empty,m.write i (pack (unpack (m.slots i) ++ unpack x)).cell)
    | 87,[.vector n g] => some (.iter n g 0,m)
    | 88,[.ptr p] => moveNext m p
    | 363,[x] => some (x,m)
    | _,_ => none

def slot : Code Item Unit := ⟨Library.slotDigest,bundle H⟩
def group : Code Item Unit := ⟨Library.groupDigest,bundle H⟩

def atSlot (d : Digest) (i : ℕ) : Site Item Unit :=
  ⟨0,[(1,bytes64 d),(2,.word i)],()⟩

def atGroup (ctx tree : Digest) (widths : ArrayView) : Site Item Unit :=
  ⟨0,[(1,bytes64 ctx),(2,bytes64 tree),(3,widths.cell)],()⟩

def slotTag := pack (utf8 "hayate/prs/slot/v1")
def groupTag := pack (utf8 "hayate/prs/tree/v1")

theorem raw_parts (tag x y z : Bytes) :
    call H (pack tag).cell (three (pack x) (pack y) (pack z)) =
      some (bytes64 (H (tag ++ x ++ y ++ z))) := by
  rw [three_parts,bytes,bytes,bytes,bytes]

theorem slot_parts (d : Digest) (s : Fin (2^32)) :
    call H slotTag.cell (two (pack (List.ofFn d)) (pack (littleEndian 4 s.val))) =
      some (bytes64 (H (slotInput d s))) := by
  rw [two_parts,slotTag,bytes,bytes,bytes]
  rfl

end DirectoryHash

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
