module
public import FormalProof4FHE.HasteBoots.HayateJointEngineHashCore

@[expose] public section
/-! Identify the exact 18-byte slot label and the two arguments fed to the nested digest. The slot is encoded as four bytes. -/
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

variable (d : Digest) (i : ℕ) (b : Bank Item)

def slotMem := (slot H).before (atSlot d i) b 2 4

theorem slot_tag : (slotMem H d i b).slots 3 = slotTag.cell := by
  apply congrArg (Cell.vector 18)
  funext j
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | _+18 => rfl

theorem slot_array : (slotMem H d i b).slots 6 =
    two (pack (List.ofFn d)) (pack (littleEndian 4 i)) := by
  apply congrArg (Cell.vector 2)
  funext j
  match j with
  | 0 | 1 | _+2 => rfl

theorem slot_return (s : Fin (2^32)) :
    (slot H).normal (atSlot d s.val) = some (bytes64 (H (slotInput d s)),()) := by
  let m := slotMem H d s.val (fun _ => .empty)
  have direct : Code.direct (slot H).vm.globals m ((slot H).exit 4) =
      some (6,0,696,[slotTag.cell,two (pack (List.ofFn d)) (pack (littleEndian 4 s.val))]) := by
    rw [← slot_tag H d s.val (fun _ => .empty),← slot_array H d s.val (fun _ => .empty)]
    rfl
  have invoke : (slot H).vm.call 696
      [slotTag.cell,two (pack (List.ofFn d)) (pack (littleEndian 4 s.val))] m =
      some (bytes64 (H (slotInput d s)),m) := by
    change (call H slotTag.cell (two (pack (List.ofFn d)) (pack (littleEndian 4 s.val)))).map (fun z => (z,m)) = _
    rw [slot_parts]
    rfl
  have go : (slot H).run (atSlot d s.val) (fun _ => .empty) 3 =
      .atBlock 6 (m.write 0 (bytes64 (H (slotInput d s)))) :=
    Code.call 2 4 rfl direct invoke
  apply Code.normal_iff.mpr
  refine ⟨4,?_⟩
  unfold Code.run at go
  rw [Machine.run,go]
  rfl

end DirectoryHash

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
