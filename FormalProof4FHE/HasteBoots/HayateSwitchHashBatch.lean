module
public import FormalProof4FHE.HasteBoots.HayateSwitchHashRemainder

@[expose] public section
/-! Each iteration of the parallel path consumes exactly eight
inputs and appends eight digests. The log records the original lane
order, including when different inputs coincide. -/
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


def prepared (hs : List Digest) (t vs : List Input) (pc : ℕ) (p : ℕ × V) : Frame :=
  ⟨pc,[(2,.custom (.hashes hs)),(5,.custom (.messages vs)),(9,.ptr 5),(16,.ptr 2),p],t⟩

theorem slices (api : Backend) (hs : List Digest) (t us vs : List Input)
    (size : us.length = 8) :
    Path api (fullChunk hs t us vs) 1 (prepared hs t vs 16 (18,.custom (.messages us))) := by
  intro b
  let m := (fullChunk hs t us vs).before (parentVM api) Code.hashGroups b 0
  change Code.Entry.has _ (Code.resume 18 16
    ((array (groupCell us)).map fun ys => (.custom (Data.messages ys),m)))
  rw [eight _ size]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem parallel (api : Backend) (hs : List Digest) (t us vs : List Input)
    (size : us.length = 8) :
    Path api (prepared hs t vs 16 (18,.custom (.messages us))) 1
      (prepared hs (t ++ us) vs 18 (17,.custom (.hashes (us.map api.hash)))) := by
  intro b
  let m := (prepared hs t vs 16 (18,.custom (.messages us))).before (parentVM api)
    Code.hashGroups b 0
  change Code.Entry.has _ (Code.resume 17 18
    ((Shake.execute (Shake.ofBackend api) us).map fun (ds,log) =>
      (.custom (.hashes ds),{m with state := t ++ log})))
  rw [Shake.execute_eq,ite_eq_left size]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem batch (api : Backend) (hs : List Digest) (t us : List Input) (le : 8 ≤ us.length) :
    Path api (hashing hs t us) 6
      (hashing (hs ++ (us.take 8).map api.hash) (t ++ us.take 8) (us.drop 8)) := by
  have size : (us.take 8).length = 8 := by rw [List.length_take,min_eq_left le]
  have path := ((pick api hs t us le).trans (slices api hs t _ _ size)).trans
    (parallel api hs t _ _ size)
  exact path.trans (k := 2) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem full_loop (api : Backend) (hs : List Digest) (t us : List Input) :
    Total api (hashing hs t us) (7*us.length+8) (post (hs ++ us.map api.hash) (t ++ us)) := by
  by_cases lt : us.length < 8
  · exact (remainder api hs t us).after (short api hs t us lt) (by omega)
  · have le := le_of_not_gt lt
    have path := batch api hs t us le
    have tail := full_loop api (hs ++ (us.take 8).map api.hash) (t ++ us.take 8) (us.drop 8)
    rw [List.append_assoc,← List.map_append,List.take_append_drop,List.append_assoc,
      List.take_append_drop] at tail
    exact tail.after path (by rw [List.length_drop]; omega)
termination_by us.length
decreasing_by rw [List.length_drop]; omega

end Hashing

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
