module
public import FormalProof4FHE.HasteBoots.HayateSwitchWeightCalls

@[expose] public section
/-! Stream the collected digest rows into the header, then enter the scalar remainder. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Finset

namespace Weight
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open InputIndexedOracle (Input Byte)
open TranscriptFrame (littleEndian)
open NativeTranscript (utf8)
open NativeRootMessage (payload)
open WhirMultiProof (Raw raw)
variable (H : Hash) (xs : Values)
attribute [local irreducible] parallel header

theorem start_path : Path H (entry xs) 5 (prepared xs) := by
  let e : Frame := ⟨4,[(1,elems xs),(2,hash (Wire.header xs.length))],[]⟩
  have init : Path H (entry xs) 2 e := by
    intro b
    let m := (entry xs).before (vm H) Code.weightDigest b 1
    change Code.Entry.has _ (Code.resume 2 4 (record m (header xs.length)))
    rw [header_eq]
    exact ⟨rfl,rfl,rfl,rfl,trivial⟩
  exact init.trans (k := 3) fun _ => ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem map_path : Path H (prepared xs) 1 (collected H xs) := by
  intro b
  let m := (prepared xs).before (vm H) Code.weightDigest b 0
  change Code.Entry.has _ (Code.resume 11 12
    (record m (parallel (Batch.execute H) (m.slots 14) (.data 0 (fun _ => .empty)) (groups xs))))
  rw [parallel_eq]
  exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

def allDigests := (first xs).map H

theorem flatten_path :
    Path H (collected H xs) 6 (streaming H xs (Wire.header xs.length) (allDigests H xs)) := by
  intro b
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_,trivial⟩
  exact congrArg digests (flat H xs)

theorem stream (buf : Bytes) (ds : List Digest) :
    Path H (streaming H xs buf ds) (5*ds.length)
      (streaming H xs (buf ++ payload ds) []) := by
  induction ds generalizing buf with
  | nil =>
    rw [payload,List.flatMap_nil,List.append_nil]
    exact fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  | cons d ds ih =>
    have add : payload (d::ds) = List.ofFn d ++ payload ds := rfl
    rw [add,← List.append_assoc,List.length_cons,Nat.mul_succ,Nat.add_comm]
    have step : Path H (streaming H xs buf (d::ds)) 5
        (streaming H xs (buf ++ List.ofFn d) ds) := fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
    exact step.trans (ih _)

def partialBuf := Wire.header xs.length ++ payload (allDigests H xs)
def rest := Blocks.chunks 255 (tail xs)

theorem leave_stream :
    Path H (streaming H xs (partialBuf H xs) []) 6
      (finishing H xs (partialBuf H xs) (first xs) 0 (rest xs)) := fun _ => ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem prefix_path : Path H (entry xs) (5+1+6+5*(allDigests H xs).length+6)
    (finishing H xs (partialBuf H xs) (first xs) 0 (rest xs)) :=
  ((((start_path H xs).trans (map_path H xs)).trans (flatten_path H xs)).trans
    (stream H xs _ _)).trans (leave_stream H xs)

end Weight

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
