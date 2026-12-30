module
public import FormalProof4FHE.HasteBoots.HayateSwitchSparseLevel

@[expose] public section
/-! At the end of a level the verifier truncates positions, hashes
exactly the accumulated messages and returns to the outer iterator.
Every group call is supplied with complete fixed-size arrays. -/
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


def grouped (fn : Hashing) (api : Backend) :=
  ∀ us : List Input, (∀ u ∈ us, u.length = 134) →
    fn.groups us = some (api.groups us,us)

def Walk.endRow (w : Walk) (pc : ℕ) (extra : Live Data) : Frame :=
  ⟨pc,extra ++ [(2,.custom (.hash w.row.root)),(39,.vector w.us.length w.get),
    (48,.custom (.hashes w.aux)),(58,.custom (.range (w.row.level+1) w.row.more))],
    w.row.trace⟩

def casting (w : Walk) := w.endRow 79 [(167,.custom (.buffers w.us))]

variable {w : Walk} {gs : List Group} {api : Backend} {fn : Hashing}

theorem cast_inputs (fn : Hashing) (h : LiveRow w gs []) : Path fn (w.frame 66) 3 (casting w) := by
  intro b
  refine ⟨rfl,rfl,rfl,rfl,?_,rfl,rfl,trivial⟩
  change Cell.vector (min w.row.n w.us.length) w.get = Cell.vector w.us.length w.get
  rw [min_eq_right h.truncate]

theorem hash_inputs (h : LiveRow w gs []) (groups : grouped fn api) :
    Path fn (casting w) 3 ((w.next api).outer w.row.root w.row.level w.row.more
      (w.row.trace ++ w.us)) := by
  have lengths : ∀ u ∈ w.us, u.length = 134 := by
    rw [h.buffers]
    intro u mem
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp mem
    exact WhirMultiProof.node_length _ _ _
  let out := w.endRow 84 [(165,.custom (.hashes (api.groups w.us)))]
  have hashed : Path fn (casting w) 1 {out with state := w.row.trace ++ w.us} := by
    intro b
    let m := (casting w).before (vm fn) Code.sparse b 0
    change Code.Entry.has _ (Code.resume 165 84 ((fn.groups w.us).map (emit m)))
    rw [groups _ lengths]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact hashed.trans (k := 2) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem truncate (h : LiveRow w gs []) (groups : grouped fn api) :
    Path fn (w.frame 59) 8 ((w.next api).outer w.row.root w.row.level w.row.more
      (w.row.trace ++ w.us)) := by
  have eq : w.i = w.row.n := h.size
  have done := test_more fn w
  simp only [eq,lt_self_iff_false,decide_false] at done
  exact (done.trans (cast_inputs fn h)).trans (hash_inputs h groups)

end Merkle

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
