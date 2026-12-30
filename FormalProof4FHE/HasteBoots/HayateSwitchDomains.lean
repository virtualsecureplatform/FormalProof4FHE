module
public import FormalProof4FHE.HasteBoots.HayateSwitchPacketRun

@[expose] public section
/-! Byte-level domain separation and recovery of the frame labels by
inspection of the actual digest preimages. Byte 11 of hayate/prs/...
distinguishes chain, draw, setup and weight. Tree preimages start with
a different byte. -/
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
variable {api : Backend} {names' : List Byte} {xs ys : List Bytes} {r t : List Byte}


def domain (x : Bytes) : Option Byte :=
  if x.head? = some 104 then x[11]? else none

def frameTag (x : Bytes) : Option Byte :=
  if domain x = some 99 then x[83]? else none

def Trace (xs : List Bytes) (r : List Byte) :=
  xs.filterMap frameTag = r ∧ ∀ k ∈ xs, domain k ≠ some 100

theorem draw_domain (d : Digest) : domain (Registry.shakeInput d) = some 100 := by rfl

theorem chain_domain (d : Digest) (i : Byte) (v : Bytes) : domain (chain d i v) = some 99 := by
  rfl

theorem chain_tag (d : Digest) (i : Byte) (v : Bytes) : frameTag (chain d i v) = some i := by
  have len : (utf8 "hayate/prs/chain/v1" ++ List.ofFn d).length = 83 := by
    rw [List.length_append,List.length_ofFn]
    decide +kernel
  rw [frameTag,chain_domain,ite_eq_left rfl,chain,List.getElem?_append_left
    (by simp only [List.length_append,len,List.length_singleton]; decide)]
  rw [List.getElem?_append_right len.le]
  rw [len]
  rfl

namespace Trace

theorem nil : Trace [] [] := ⟨rfl,by simp⟩

theorem append (a : Trace xs r) (b : Trace ys t) : Trace (xs ++ ys) (r ++ t) := by
  refine ⟨by rw [List.filterMap_append,a.1,b.1],?_⟩
  intro x hx
  exact (List.mem_append.mp hx).elim (a.2 x) (b.2 x)

theorem silent {x : Bytes} (a : domain x ≠ some 99) (b : domain x ≠ some 100) :
    Trace [x] [] := by
  simp [Trace,frameTag,a,b]

theorem cons {x : Bytes} (a : Trace [x] []) (b : Trace xs r) : Trace (x::xs) r := a.append b

theorem one (d : Digest) (i : Byte) (v : Bytes) : Trace [chain d i v] [i] := by
  simp [Trace,chain_tag,chain_domain]

theorem frames (d : Digest) (i : Byte) (v : Bytes) (tail : Trace xs r) :
    Trace (chain d i v :: xs) (i::r) := (one d i v).append tail

theorem no_draw (a : Trace xs r) (k : Bytes) (mem : k ∈ xs) (d : Digest) :
    k ≠ Registry.shakeInput d := by
  rintro rfl
  exact a.2 _ mem (draw_domain _)

theorem setup (role : Bool) (extra : Bytes) : Trace [setupInput role extra] [] := by
  have h : domain (setupInput role extra) = some 115 := by rfl
  exact silent (by rw [h]; decide) (by rw [h]; decide)

theorem weights (i : ℕ) (v : List Sextic) : Trace [block i v] [] := by
  have h : domain (block i v) = some 119 := by rfl
  exact silent (by rw [h]; decide) (by rw [h]; decide)

theorem vec (H : Hash) (v : List Sextic) : Trace [vector H v] [] := by
  have h : domain (vector H v) = some 119 := by rfl
  exact silent (by rw [h]; decide) (by rw [h]; decide)

theorem leaf_key (i : ℕ) (v : Column m) : Trace [leaf i v] [] := by
  have h : domain (leaf i v) = none := by rfl
  exact silent (by rw [h]; decide) (by rw [h]; decide)

theorem node_key (level i : ℕ) (v : WhirMultiProof.Pair) :
    Trace [WhirMultiProof.node level i v] [] := by
  have h : domain (WhirMultiProof.node level i v) = none := by rfl
  exact silent (by rw [h]; decide) (by rw [h]; decide)

theorem quiet (h : ∀ x ∈ xs, Trace [x] []) : Trace xs [] := by
  induction xs with
  | nil => exact nil
  | cons x xs ih =>
    exact cons (h x List.mem_cons_self) (ih fun k hk => h k (List.mem_cons_of_mem _ hk))

theorem blocks_ok (w : List Sextic) : Trace (blocks w) [] := by
  apply quiet
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_mapIdx.mp hx
  exact weights _ _

end Trace

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
