module
public import FormalProof4FHE.HasteBoots.HayateSwitchSparseGroups

@[expose] public section
/-! Correspondence between the truncated position vector and the
parallel digest vector at level boundaries. The next level starts
with an empty output buffer and an unchanged auxiliary suffix. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open InputIndexedOracle (Byte Input)
open NativeRootMessage (Digest)
open WhirMultiProof (Raw Pair Entry Group node single group)
open TranscriptFrame (littleEndian)
open Wire

namespace Merkle
variable {n d width : ℕ}


structure Buffer where
  n : ℕ
  get : ℕ → V
  hashes : List Digest
  aux : List Digest

structure Valid (b : Buffer) (xs : List Entry) : Prop where
  fits : b.n < 2^64
  size : b.n = xs.length
  hashes : b.hashes = xs.map Prod.snd
  atIndex : ∀ j (lt : j < xs.length), b.get j = .word xs[j].1
  small : ∀ x ∈ xs, x.1 < 2^32

def Buffer.outer (b : Buffer) (root : Digest) (l d : ℕ) (t : List Input) : Frame :=
  ⟨51,[(2,.custom (.hash root)),(39,.vector b.n b.get),(41,.custom (.hashes b.hashes)),
    (48,.custom (.hashes b.aux)),(58,.custom (.range (l+1) d))],t⟩

def Buffer.walk (b : Buffer) (root : Digest) (l d : ℕ) (t : List Input) : Walk :=
  ⟨⟨root,l+1,d,t,b.n,b.hashes⟩,b.get,b.aux,[],0⟩

variable {b : Buffer} {xs : List Entry} {w : Walk} {gs : List Group}

theorem Valid.positions (h : Valid b xs) : indices b.n b.get = xs.map Prod.fst := by
  apply List.ext_getElem
  · simp [indices,h.size]
  intro j hj lt
  have le : j < xs.length := by simpa using lt
  simp [indices,h.atIndex j le,num]

theorem Valid.start (h : Valid b xs) (root : Digest) (l d : ℕ) (t : List Input) :
    LiveRow (b.walk root l d t) [] xs := by
  refine ⟨h.fits,by simp [Buffer.walk,h.size],le_rfl,rfl,by simp,by simp,?_⟩
  intro j lt
  simp [Buffer.walk,h.atIndex j lt,h.hashes,List.getElem?_eq_getElem lt]
  exact h.small _ (List.getElem_mem lt)

theorem start_level (fn : Hashing) (b : Buffer) (root : Digest) (l d : ℕ) (t : List Input) :
    Path fn (b.outer root l (d+1) t) 4 ((b.walk root l d t).frame 59) :=
  fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

def Walk.next (w : Walk) (api : Backend) : Buffer :=
  ⟨w.us.length,w.get,api.groups w.us,w.aux⟩

theorem LiveRow.truncate (h : LiveRow w gs []) : w.us.length ≤ w.row.n := by
  have endAt : w.i = w.row.n := h.size
  rw [h.count,← endAt]
  exact h.gap

theorem LiveRow.packed (h : LiveRow w gs []) (api : Backend) :
    Valid (w.next api) (api.hashLevel w.row.level gs) := by
  have same : api.hashLevel w.row.level gs = (gs.map Prod.fst).zip (api.groups w.us) := by
    rw [Backend.hashLevel,h.buffers]
  have len : (api.groups w.us).length = gs.length := by
    rw [Backend.groups_eq,List.length_map,h.count]
  have eq : (gs.map Prod.fst).length = (api.groups w.us).length := by simp [len]
  rw [same]
  refine ⟨lt_of_le_of_lt h.truncate h.fits,?_,(List.map_snd_zip eq.ge).symm,?_,?_⟩
  · simp [Walk.next,List.length_zip,len,h.count]
  · intro j lt
    have bound : j < gs.length := by simpa [List.length_zip,len] using lt
    rw [List.getElem_zip,List.getElem_map]
    exact h.done j bound
  · intro x hx
    have mem := List.mem_map_of_mem (f := Prod.fst) hx
    rw [List.map_fst_zip eq.le] at mem
    obtain ⟨g,hg,e⟩ := List.mem_map.mp mem
    rw [← e]
    exact h.small g hg

end Merkle

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
