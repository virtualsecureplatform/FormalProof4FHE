module
public import FormalProof4FHE.HasteBoots.HayateJointEngineHashShape

@[expose] public section
/-! Nested digest calls from the group and slot bodies return exactly the directory commitment, with the same ideal byte function. -/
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

variable (x : Shape) (b : Bank Item)

theorem final_call :
    call H groupTag.cell
      (three (pack (List.ofFn x.context)) (pack (List.ofFn x.tree)) (pack (serialized x.counts))) =
      some (bytes64 (H (groupInput x))) := by
  rw [groupTag,raw_parts,groupInput,serialized,← List.append_assoc]

theorem group_done :
    (group H).agrees (finished x.context x.tree (serialized x.counts))
      (bytes64 (H (groupInput x))) () True := by
  refine (Code.ends (ans := bytes64 (H (groupInput x))) (out := ()) 6 ?_).change (by simp)
  intro bank
  let m := groupMem H x.context x.tree (serialized x.counts) bank
  let parts := three (pack (List.ofFn x.context)) (pack (List.ofFn x.tree)) (pack (serialized x.counts))
  have direct : Code.direct (group H).vm.globals m ((group H).exit 21) =
      some (22,0,696,[groupTag.cell,parts]) := by
    unfold parts
    rw [← group_tag H x.context x.tree (serialized x.counts) bank,
      ← group_array H x.context x.tree (serialized x.counts) bank]
    rfl
  have invoke : (group H).vm.call 696 [groupTag.cell,parts] m =
      some (bytes64 (H (groupInput x)),m) := by
    change (call H groupTag.cell parts).map (fun z => (z,m)) = _
    unfold parts
    rw [final_call]
    rfl
  have go : (group H).run (finished x.context x.tree (serialized x.counts)) bank 4 =
      .atBlock 22 (m.write 0 (bytes64 (H (groupInput x)))) :=
    Code.call 3 21 rfl direct invoke
  unfold Code.run at go ⊢
  rw [Machine.run,Machine.run,go]
  rfl

theorem group_return :
    (group H).normal (atGroup x.context x.tree (widths x.counts)) =
      some (bytes64 (H (groupInput x)),()) :=
  Code.reached ((written H x.context x.tree x.counts).agree (group_done H x))

def hashGroup (ctx d : Digest) (w : ArrayView) :=
  ((group H).normal (atGroup ctx d w)).map Prod.fst

def hashSlot (d : Digest) (s : ℕ) :=
  ((slot H).normal (atSlot d s)).map Prod.fst

def commitment (x : Shape) (s : Fin (2^32)) :=
  (hashGroup H x.context x.tree (widths x.counts)).bind fun root =>
    match root with
    | .custom (.digest d) => hashSlot H d s.val
    | _ => none

theorem commitment_eq (s : Fin (2^32)) :
    commitment H x s = some (bytes64 (Joint.digest H x s)) := by
  rw [commitment,hashGroup,group_return H x]
  change hashSlot H (H (groupInput x)) s.val = _
  rw [hashSlot,slot_return H _ s]
  rfl

end DirectoryHash

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
