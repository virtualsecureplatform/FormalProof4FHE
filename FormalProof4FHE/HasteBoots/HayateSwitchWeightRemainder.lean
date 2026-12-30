module
public import FormalProof4FHE.HasteBoots.HayateSwitchWeightStream

@[expose] public section
/-! Hash the remaining blocks one at a time, preserving the wrapped machine index and query order. -/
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
variable (H : Hash) (xs : Values) (buf : Bytes) (log : Log) (j : ℕ)
attribute [local irreducible] scalar

def pending (ys : List Values) := ys.mapIdx fun i y => blockKey (start xs + (j+i)) y

theorem pending_cons (y : Values) (ys : List Values) :
    pending xs j (y::ys) = blockKey (start xs+j) y :: pending xs (j+1) ys := by
  rw [pending,List.mapIdx_cons,pending]
  simp only [add_zero,add_assoc,add_comm 1]

theorem pending_last : pending xs 0 (rest xs) = last xs := by
  simp only [pending,Nat.zero_add,last,Blocks.serial,rest]

def after (y : Values) (ys : List Values) : Frame :=
  let key := blockKey (start xs+j) y
  ⟨38,[(2,hash buf),(10,combined H xs),(37,remaining (j+1) ys),
    (45,.ptr 2),(49,digest (H key))],log ++ [key]⟩

theorem hash_one (y : Values) (ys : List Values) :
    Path H (finishing H xs buf log j (y::ys)) 4 (after H xs buf log j y ys) := by
  intro b
  let m := (finishing H xs buf log j (y::ys)).before (vm H) Code.weightDigest b 3
  change Code.Entry.has _ (Code.resume 49 38
    (record m (scalar H (Batch.index (rows H (batches xs)).length j) y)))
  rw [size,scalar_eq,Batch.index_eq]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem append_one (y : Values) (ys : List Values) :
    let key := blockKey (start xs+j) y
    Path H (finishing H xs buf log j (y::ys)) 7
      (finishing H xs (buf ++ List.ofFn (H key)) (log ++ [key]) (j+1) ys) :=
  (hash_one H xs buf log j y ys).trans (k := 3) fun _ => ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem append_rest (ys : List Values) :
    let keys := pending xs j ys
    Path H (finishing H xs buf log j ys) (7*ys.length)
      (finishing H xs (buf ++ payload (keys.map H)) (log ++ keys) (j+ys.length) []) := by
  dsimp only
  induction ys generalizing buf log j with
  | nil =>
    simp only [pending,List.mapIdx_nil,List.map_nil,payload,List.flatMap_nil,
      List.append_nil,List.length_nil,Nat.add_zero]
    exact fun _ => ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩
  | cons y ys ih =>
    let key := blockKey (start xs+j) y
    have step := (append_one H xs buf log j y ys).trans
      (ih (buf ++ List.ofFn (H key)) (log ++ [key]) (j+1))
    rw [pending_cons,List.length_cons,Nat.mul_succ,Nat.add_comm (7*ys.length),List.map_cons]
    simp only [payload,List.flatMap_cons,List.append_assoc,List.cons_append,List.nil_append,
      add_assoc,add_comm 1,key] at step ⊢
    exact step

theorem accum : partialBuf H xs ++ payload ((last xs).map H) = Wire.vector H (xs.map Serialize.lift) := by
  rw [Wire.vector,List.length_map,← all_keys,List.map_append,partialBuf,allDigests,payload,payload,payload,
    List.flatMap_append,List.append_assoc]

theorem all_path :
    Path H (entry xs) (5+1+6+5*(allDigests H xs).length+6+7*(rest xs).length)
      (finishing H xs (Wire.vector H (xs.map Serialize.lift)) (Wire.blocks (xs.map Serialize.lift)) (rest xs).length []) := by
  have step := (prefix_path H xs).trans (append_rest H xs _ _ _ (rest xs))
  rw [pending_last,accum,all_keys,Nat.zero_add] at step
  exact step

end Weight

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
