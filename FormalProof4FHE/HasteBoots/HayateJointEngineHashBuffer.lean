module
public import FormalProof4FHE.HasteBoots.HayateJointEngineHashSlot

@[expose] public section
/-! Run the initial length prefix and one element of the group_digest shape loop, retaining the same context and tree digest. -/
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

def memory : Live Item :=
  [(1,bytes64 ctx),(2,bytes64 d),(4,(pack bs).cell),(20,.iter w.len w.get i)]
def loop : Site Item Unit := ⟨12,memory ctx d w i bs,()⟩
def test (x : Slot) : Site Item Unit := ⟨13,(21,x)::memory ctx d w i bs,()⟩

theorem length_written :
    (group H).leads (atGroup ctx d w) (loop ctx d w 0 (littleEndian 8 w.len)) := by
  have eq : (group H).leads (atGroup ctx d w) (loop ctx d w 0
      (unpack (pack []).cell ++ unpack (pack (littleEndian 8 w.len)).cell)) :=
    Code.path 7 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩)
  rw [bytes,bytes,List.nil_append] at eq
  exact eq

theorem read (b : Bank Item) :
    let m := (group H).before (loop ctx d w i bs) b 0 12
    (group H).run (loop ctx d w i bs) b 1 = resume 13 21
      (if i < w.len then some (.present (w.get i),m.write 20 (.iter w.len w.get (i+1)))
        else some (.absent,m)) := rfl

theorem next_word (n : ℕ) (more : i < w.len) (eq : w.get i = .word n) :
    (group H).leads (loop ctx d w i bs) (loop ctx d w (i+1) (bs ++ littleEndian 8 n)) := by
  have next : (group H).leads (loop ctx d w i bs) (test ctx d w (i+1) bs (.present (w.get i))) := by
    let m := fun b => (group H).before (loop ctx d w i bs) b 0 12
    refine Code.hop 1 (m := fun b => ((m b).write 20 (.iter w.len w.get (i+1))).write 21
      (.present (w.get i))) ?_ (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
    intro b
    simpa only [ite_eq_left more] using! read H ctx d w i bs b
  rw [eq] at next
  have put : (group H).leads (test ctx d w (i+1) bs (.present (.word n)))
      (loop ctx d w (i+1) (unpack (pack bs).cell ++ unpack (pack (littleEndian 8 n)).cell)) :=
    Code.path 4 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩)
  rw [bytes,bytes] at put
  exact next.trans put

def finished (ctx d : Digest) (bs : Bytes) : Site Item Unit :=
  ⟨14,[(1,bytes64 ctx),(2,bytes64 d),(4,(pack bs).cell)],()⟩

theorem done :
    (group H).leads (loop ctx d w w.len bs) (finished ctx d bs) := by
  have next : (group H).leads (loop ctx d w w.len bs) (test ctx d w w.len bs .absent) := by
    refine Code.hop 1 (m := fun b =>
      ((group H).before (loop ctx d w w.len bs) b 0 12).write 21 .absent) ?_
      (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
    intro b
    simpa only [ite_eq_right (Nat.lt_irrefl _)] using! read H ctx d w w.len bs b
  exact next.trans (Code.path 1 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,trivial⟩))

end DirectoryHash

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
