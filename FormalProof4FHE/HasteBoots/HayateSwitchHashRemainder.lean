module
public import FormalProof4FHE.HasteBoots.HayateSwitchHashCalls

@[expose] public section
/-! Scalar remainder and the transition out of the complete-group
loop. The final incomplete chunk is not consumed by chunks_exact. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open InputIndexedOracle (Byte Input)
open NativeRootMessage (Digest)
open WhirMultiProof (Raw raw)
open TranscriptFrame (littleEndian)
open Wire

namespace Hashing
variable {n d width : ℕ}


theorem remainder (api : Backend) (hs : List Digest) (t us : List Input) :
    Total api (scalar hs t us) (7*us.length + 3) (post (hs ++ us.map api.hash) (t ++ us)) := by
  induction us generalizing hs t with
  | nil =>
    simp only [List.map_nil,List.append_nil]
    exact Code.Total.returned (v := .custom (.hashes hs)) (s := t) (fun _ => rfl) ⟨rfl,rfl⟩
  | cons u us ih =>
    have path : Path api (scalar hs t (u::us)) 7
        (scalar (hs ++ [api.hash u]) (t ++ [u]) us) := fun _ => ⟨rfl,rfl,rfl,rfl,trivial⟩
    have tail := ih (hs ++ [api.hash u]) (t ++ [u])
    rw [List.append_assoc,List.singleton_append,List.append_assoc,List.singleton_append] at tail
    rw [List.map_cons,List.length_cons]
    exact tail.after path (by omega)

def lastChunk (hs : List Digest) (t us : List Input) : Frame :=
  ⟨11,[(2,.custom (.hashes hs)),(5,.custom (.messages us)),(10,.absent)],t⟩

theorem short (api : Backend) (hs : List Digest) (t us : List Input) (lt : us.length < 8) :
    Path api (hashing hs t us) 5 (scalar hs t us) := by
  have done : Path api (hashing hs t us) 1 (lastChunk hs t us) := by
    intro b
    let m := (hashing hs t us).before (parentVM api) Code.hashGroups b 0
    change Code.Entry.has _ (Code.resume 10 11 (batchNext m 5 us))
    rw [batchNext,ite_eq_left lt]
    exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact done.trans (k := 4) (fun _ => ⟨rfl,rfl,rfl,rfl,trivial⟩)

def fullChunk (hs : List Digest) (t us vs : List Input) : Frame :=
  ⟨13,[(2,.custom (.hashes hs)),(5,.custom (.messages vs)),(9,.ptr 5),
    (10,.present (groupCell us))],t⟩

theorem pick (api : Backend) (hs : List Digest) (t us : List Input) (le : 8 ≤ us.length) :
    Path api (hashing hs t us) 2 (fullChunk hs t (us.take 8) (us.drop 8)) := by
  let mid := fullChunk hs t (us.take 8) (us.drop 8)
  have call : Path api (hashing hs t us) 1 {mid with pc := 11} := by
    intro b
    let m := (hashing hs t us).before (parentVM api) Code.hashGroups b 0
    change Code.Entry.has _ (Code.resume 10 11 (batchNext m 5 us))
    rw [batchNext,ite_eq_right (not_lt.mpr le)]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact call.trans (k := 1) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

end Hashing

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
