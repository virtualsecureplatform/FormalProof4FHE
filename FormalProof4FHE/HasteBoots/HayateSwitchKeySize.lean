module
public import FormalProof4FHE.HasteBoots.HayateSwitchReadHonest

@[expose] public section
/-! A fixed 128 MiB domain contains every digest input on a
successful run once the setup strings fit. The estimates are derived from
the actual field layouts and schedule sizes, including direct weights. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

namespace Wire
open InputIndexedOracle (Input Byte)
open NativeRootMessage (Digest payload)
open NativeTranscript (utf8)
open TranscriptFrame (littleEndian sized)
open WhirMultiProof (Raw Cache raw raw_inj raw_len array array_len array_inj)

open PublicCoin

set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1024

open WhirMultiProof (Adds Collision Safe)
open WhirCacheAgreement (Extends)
open HayateDatabase (Probe)
open HayateFollow (Decoder)

variable {m n : ℕ} {old final : Cache}
open HayateDesign

namespace Replay

open HayateGoldSix NativeFields Plan

variable {b : Registry} {H : Hash} {names : Names} {f : Feed} {style : Metadata}
    {s : Cursor} {d : ℕ} {p q : Plan K}

namespace Size
variable {api : Backend} {xs ys : List Bytes} {root : Digest} {rest : SetupTail}


def Fits (xs : List Bytes) := ∀ k ∈ xs, k.length ≤ 2^27

def Small (p : Plan K) :=
  p.k ≤ 262144 ∧ 2^p.d ≤ 16 ∧ p.t ≤ 7 ∧ p.count ≤ 210

def Proper (rest : SetupTail) := ∀ role, (setupInput role (rest role)).length ≤ 2^27

def Layout : {p : Plan K} → Route p → Prop
  | p,.last _ => Small p
  | p,.step _ tail => Small p ∧ Layout tail

theorem valid (a : Setup) :
    Layout (switching (E := K) liveRoots a) ∧ Layout (rotation (E := K) liveRoots a) := by
  simp only [switching,rotation,Layout,Small,plan]
  decide +kernel

namespace Fits
theorem nil : Fits [] := by simp [Fits]

theorem add (u : Fits xs) (v : Fits ys) : Fits (xs ++ ys) := by
  intro k hk
  exact (List.mem_append.mp hk).elim (u k) (v k)

theorem cons (x : Bytes) (ok : x.length ≤ 2^27) (h : Fits xs) : Fits (x :: xs) := by
  intro k hk
  rcases List.mem_cons.mp hk with rfl|mem
  · exact ok
  exact h _ mem

theorem chain_le (d : Digest) (t : Byte) {x : Bytes} (le : x.length ≤ 2^26) :
    (chain d t x).length ≤ 2^27 := by
  have tag : (utf8 "hayate/prs/chain/v1").length = 19 := by decide +kernel
  simp only [chain,sized,List.length_append,tag,List.length_ofFn,List.length_singleton,
    TranscriptFrame.littleEndian_length]
  omega

theorem field_le {w : List Sextic} (le : w.length ≤ 262144) :
    (fields w).length ≤ 2^26 := by rw [fields_length]; omega

theorem block_le (j : ℕ) {w : List Sextic} (le : w.length ≤ 262144) :
    (block j w).length ≤ 2^27 := by
  have tag : (utf8 "hayate/prs/weight-block/v2").length ≤ 64 := by decide +kernel
  simp only [block,List.length_append,TranscriptFrame.littleEndian_length,fields_length]
  omega

theorem chunk_le {x : List Sextic} {w : List (List Sextic)} (mem : x ∈ w) :
    x.length ≤ w.flatten.length := by
  induction w with
  | nil => contradiction
  | cons u w ih =>
    simp only [List.flatten_cons,List.length_append]
    rcases List.mem_cons.mp mem with rfl|m
    · omega
    exact (ih m).trans (by omega)

theorem block_keys {w : List Sextic} (le : w.length ≤ 262144) :
    Fits (blocks w) := by
  intro k hk
  obtain ⟨i,_,rfl⟩ := List.mem_mapIdx.mp hk
  apply block_le
  have t := chunk_le (List.getElem_mem (l := Blocks.chunks 255 w) (n := i) (by assumption))
  rw [Blocks.flatten] at t
  exact t.trans le

theorem vector_le (H : Hash) {w : List Sextic} (le : w.length ≤ 262144) :
    (vector H w).length ≤ 2^27 := by
  have tag : (utf8 "hayate/prs/weight-vector/v2").length ≤ 64 := by decide +kernel
  simp only [vector,header,List.length_append,NativeRootMessage.payload_length,
    TranscriptFrame.littleEndian_length,List.length_map,block_count]
  omega
end Fits

end Size


end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
