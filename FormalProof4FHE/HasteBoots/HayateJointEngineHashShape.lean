module
public import FormalProof4FHE.HasteBoots.HayateJointEngineHashBuffer

@[expose] public section
/-! Serialize every row count in slot order, including zero-length lists and all trailing words. -/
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

variable (ctx d : Digest) (w : ArrayView) (i : ℕ) (bs : Bytes)

theorem all_words (xs : List Raw) (len : w.len = i+xs.length)
    (read : ∀ j x, xs[j]? = some x → w.get (i+j) = .word x.val) :
    (group H).leads (loop ctx d w i bs) (finished ctx d (bs ++ xs.flatMap raw)) := by
  induction xs generalizing i bs with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at len
    rw [List.flatMap_nil,List.append_nil,←len]
    exact done H ctx d w bs
  | cons x xs ih =>
    rw [List.length_cons] at len
    rw [List.flatMap_cons,← List.append_assoc]
    apply (next_word H ctx d w i bs x.val (by omega) (read 0 x rfl)).trans
    refine ih _ _ (by omega) ?_
    intro j y eq
    rw [show i+1+j = i+(j+1) by omega]
    exact read (j+1) y eq

def widths (xs : List Raw) := ofList (Cell.word (X := Item) ∘ Fin.val) xs
def serialized (xs : List Raw) := littleEndian 8 xs.length ++ xs.flatMap raw

theorem written (xs : List Raw) :
    (group H).leads (atGroup ctx d (widths xs)) (finished ctx d (serialized xs)) := by
  apply (length_written H ctx d (widths xs)).trans
  refine all_words H ctx d _ 0 _ xs (by simp [widths,ofList]) ?_
  intro j x eq
  rw [Nat.zero_add]
  exact ofList_get _ xs eq

variable (b : Bank Item)

def groupMem := (group H).before (finished ctx d bs) b 3 21

theorem group_tag : (groupMem H ctx d bs b).slots 34 = groupTag.cell := by
  apply congrArg (Cell.vector 18)
  funext j
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | _+18 => rfl

theorem group_array : (groupMem H ctx d bs b).slots 37 =
    three (pack (List.ofFn ctx)) (pack (List.ofFn d)) (pack bs) := by
  apply congrArg (Cell.vector 3)
  funext j
  match j with
  | 0 | 1 | 2 | _+3 => rfl

end DirectoryHash

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
