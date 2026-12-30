module
public import FormalProof4FHE.HasteBoots.HayateSwitchSparseRoot

@[expose] public section
/-! Induct over the outer inclusive level iterator. At most the
original number of entries survives any level, giving a uniform fuel
bound for successful and unsuccessful paths. -/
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


def cost (cap d : ℕ) := d * (12 + 33*cap) + 15

theorem extend (api : Backend) (root : Digest) (d l : ℕ) (xs : List Entry)
    (aux : List Digest) (gs : List Group) (rest : List Digest) (t : List Input)
    (hg : group xs aux = some (gs,rest)) :
    (api.run root (d+1) l xs aux).map (t ++ ·) =
      (api.run root d (l+1) (api.hashLevel (l+1) gs) rest).map
        ((t ++ Backend.inputs (l+1) gs) ++ ·) := by
  rw [Backend.run,hg]
  simp
  cases api.run root d (l+1) (api.hashLevel (l+1) gs) rest <;> rfl

theorem levels {fn : Hashing} {api : Backend} (groups : grouped fn api)
    (root : Digest) (cap d l : ℕ) (t : List Input) (b : Buffer) (xs : List Entry)
    (valid : Valid b xs) (limit : b.n ≤ cap) :
    Total fn (b.outer root l d t) (cost cap d)
      (outcome ((api.run root d l xs b.aux).map (t ++ ·))) := by
  induction d generalizing l b t xs with
  | zero => simpa [cost] using finish fn api valid root l t
  | succ d ih =>
    have size := valid.size
    have path := start_level fn b root l d t
    refine Code.Total.after (k := 33*xs.length + (8 + cost cap d)) ?_ path ?_
    · apply traverse fn (8 + cost cap d) _ xs _ [] (valid.start root l d t)
      change More fn _ _ _ (complete [] xs b.aux)
      cases hg : group xs b.aux with
      | none =>
        simp only [complete,hg,Option.map_none,More]
        rw [Backend.run,hg]
        rfl
      | some pair =>
        obtain ⟨gs,rest⟩ := pair
        simp only [complete,hg,Option.map_some,List.nil_append,More]
        intro w row aux done
        have smaller : (w.next api).n ≤ cap :=
          done.truncate.trans (by rw [row]; exact limit)
        have endPath := truncate done groups
        rw [show w.row.root = root by rw [row]; rfl,show w.row.more = d by rw [row]; rfl] at endPath
        have tail := ih w.row.level (w.row.trace ++ w.us) (w.next api)
          (api.hashLevel w.row.level gs) (done.packed api) smaller
        have out := tail.after endPath (m := 8 + cost cap d) le_rfl
        rw [extend api root d l xs b.aux gs rest t hg]
        change Total fn _ _ (outcome ((api.run root d w.row.level
          (api.hashLevel w.row.level gs) w.aux).map ((w.row.trace ++ w.us) ++ ·))) at out
        rw [done.buffers,row,aux] at out
        exact out
    · unfold cost
      rw [Nat.succ_mul d]
      omega

end Merkle

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
