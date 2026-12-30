module
public import FormalProof4FHE.HasteBoots.HayateSwitchScalars
public import FormalProof4FHE.HasteBoots.HayateSwitchOptimized

@[expose] public section
/-! Sparse authentication for either base or extension columns and the exact
correspondence between the two position orders. -/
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


/-- Merkle authentication and batching enumerate exactly the same list,
including when different raw indices become the same column. -/
theorem position_order {t n : ℕ} (ids : Fin t → Fin n) :
    Wire.positions ids = ((picks ids).sort (· ≤ ·)).map Fin.val := by
  refine List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ => le_antisymm)
    ((List.pairwise_mergeSort' (· ≤ ·) _).sublist (List.dedup_sublist _)) ?_ ?_
  · rw [List.pairwise_map]
    exact (picks ids).pairwise_sort (· ≤ ·)
  · unfold Wire.positions
    rw [List.perm_ext_iff_of_nodup (List.nodup_dedup _)
      (((picks ids).sort_nodup (· ≤ ·)).map Fin.val_injective)]
    intro i
    simp [List.mem_mergeSort,List.mem_ofFn,picks]

structure Sparse where
  symbols : List Raw
  siblings : List Digest

structure Format (p : Plan K) where
  width : ℕ
  decode : Column width → Bits p.d → K

def prime (p : Plan K) : Format p := ⟨2^p.d,baseColumn⟩
def sexticFmt (p : Plan K) : Format p := ⟨2^p.d * 6,extColumn HayateGoldSix.basis⟩

def Format.committed (fmt : Format p) (b : Registry) (root : Digest) : p.Columns :=
  Backend.oracle fmt.decode b.cache root p.n.log2

def Format.observe (fmt : Format p) (op : Sparse) (ids : p.Draws) (γ : Fin p.d → K)
    (i : p.Col) := values γ fmt.decode (unpack fmt.width (Wire.positions ids) op.symbols i.val)

def Format.authenticate (fmt : Format p) (api : Backend) (op : Sparse)
    (root : Digest) (ids : p.Draws) :=
  api.authenticate fmt.width root p.n.log2 (Wire.positions ids) op.symbols op.siblings

theorem safe_self (b : Registry) (root : Digest) (depth : ℕ) :
    Safe b.cache b.cache root depth := by
  refine ⟨b.unique,?_⟩
  rintro ⟨_,_,_,h,k⟩
  exact k h

theorem observed {op : Sparse} {ids : p.Draws} {fmt : Format p} {root : Digest}
    {api : Backend} {keys : List Bytes} (γ : Fin p.d → K)
    (auth : fmt.authenticate api op root ids = some keys)
    (seen : ∀ x ∈ keys, b.has x ∧ b.hash x = api.hash x) :
    ∀ i ∈ picks ids, fmt.observe op ids γ i = collapse γ (fmt.committed b root) i := by
  have logged : api.Seen b.cache keys := by
    intro x hx
    rw [← (seen x hx).2]
    exact (seen x hx).1
  exact Backend.collapse_reads γ fmt.decode ids auth logged (safe_self b _ _)

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
