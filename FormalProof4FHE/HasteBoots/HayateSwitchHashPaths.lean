module
public import FormalProof4FHE.HasteBoots.HayateSwitchHashFill

@[expose] public section
/-! Select the hashing path using the actual count of positions.
The full case fills eight lanes. The other case consumes exactly the
scalar map on the zipped columns. -/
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


def State.prepend (s : State) (g : Chunk) := {s with gs := g :: s.gs}

theorem read_chunk (api : Backend) (s : State) (g : Chunk) :
    LeafPath api ((s.prepend g).frame 16) 4
      (s.read g (if decide (g.1.length = 8) then 23 else 24)) :=
  fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem scalar_path (api : Backend) (s : State) (g : Chunk) :
    LeafPath api (s.read g 24) 7 ((s.append api ((work s.w g).map item)).frame 16) := by
  have call : LeafPath api (s.read g 24) 5 ((s.append api ((work s.w g).map item)).frame 34) := by
    intro b
    let m := (s.read g 24).before (vm api) Code.leaves b 4
    change Code.Entry.has _ (Code.resume 78 34 (show Option (V × Mem) from do
      let (hs,us) ← sequential api (work s.w g)
      extend {m with state := m.state ++ us} 4 hs))
    rw [sequential_eq]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact call.trans (k := 2) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem make_jobs (api : Backend) (s : State) (g : Chunk) (cap : s.buf.length = 8)
    (full : g.1.length = 8) :
    LeafPath api (s.read g 23) 6 (s.fill 0 (work s.w g)) := by
  intro b
  refine ⟨rfl,rfl,?_,rfl,rfl,rfl,rfl,trivial⟩
  change Cell.custom (Data.jobs 7 0 ((g.1.take s.buf.length).zip
    (Columns.pieces s.w g.2))) = _
  rw [List.take_of_length_le (full.trans cap.symm).le]
  rfl

theorem lanes_path (api : Backend) (s : State) (g : Chunk) (cap : s.buf.length = 8)
    (full : g.1.length = 8) (eight : (work s.w g).length = 8)
    (size : ∀ x ∈ work s.w g, x.2.length = s.w) :
    let us := (work s.w g).map item
    LeafPath api (s.read g 23) 94 (((s.withBuf us).append api us).frame 16) := by
  have path := filled api s (work s.w g) (cap.trans eight.symm) size
  rw [eight] at path
  exact ((make_jobs api s g cap full).trans path).trans
    (hash_eight api _ (by simp [State.withBuf,eight]))

theorem chunk_path (api : Backend) (s : State) (g : Chunk) (cap : s.buf.length = 8)
    (len : (work s.w g).length = g.1.length) (size : ∀ x ∈ work s.w g, x.2.length = s.w) :
    let us := (work s.w g).map item
    ∃ k ≤ 98, ∃ buf : List Message, buf.length = 8 ∧
      LeafPath api ((s.prepend g).frame 16) k (((s.withBuf buf).append api us).frame 16) := by
  have read := read_chunk api s g
  by_cases full : g.1.length = 8
  · rw [decide_eq_true full] at read
    exact ⟨98,le_rfl,_,by rw [List.length_map,len,full],
      read.trans (lanes_path api s g cap full (len.trans full) size)⟩
  · rw [decide_eq_false full] at read
    exact ⟨11,by decide,s.buf,cap,read.trans (scalar_path api s g)⟩

end Hashing

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
