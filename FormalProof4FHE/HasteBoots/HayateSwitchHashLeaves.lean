module
public import FormalProof4FHE.HasteBoots.HayateSwitchHashRows

@[expose] public section
/-! Execute the sparse leaf helper on raw words from an arbitrary
opening. Only the length is checked before entering this path. -/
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


def leafArgs (ids : List ℕ) (xs : List Raw) (width : ℕ) : List V :=
  [.custom (.indices ids),.custom (.raw xs),.word width]

def initial (ids : List ℕ) (xs : List Raw) (width : ℕ) : Frame :=
  ⟨0,[(1,.custom (.indices ids)),(2,.custom (.raw xs)),(3,.word width)],[]⟩

def leaves (api : Backend) (ids : List ℕ) (xs : List Raw) (width : ℕ) :=
  evalHashes (leafVM api Transcript.pack) Code.leaves
    (8+(98*(Blocks.chunks 7 ids).length+4)) (leafArgs ids xs width)

theorem leaf_start (api : Backend) (f : ℕ → Column width) (ids : List ℕ)
    (pos : 0 < width) (fit : 8*width < 2^64) :
    LeafPath api (initial ids (symbols f ids) width) 8
      ((rowState f (Blocks.chunks 7 ids) (List.replicate 8 []) [] []).frame 16) := by
  intro b
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_,trivial⟩
  change Cell.custom (Data.chunks ((Blocks.chunks 7 ids).zip
    (Blocks.chunks (8*width % 2^64 - 1) (symbols f ids)))) = _
  rw [Nat.mod_eq_of_lt fit,chunk_symbols pos,zip_map]
  rfl

theorem leaves_symbols (api : Backend) (f : ℕ → Column width) (ids : List ℕ)
    (pos : 0 < width) (fit : 8*width < 2^64) (nd : ids.Nodup) :
    let us := leafInputs (Serialize.columns f) ids
    leaves api ids (symbols f ids) width = some (api.groups us,us) := by
  have run := rows api f pos (Blocks.chunks 7 ids) (by rwa [Blocks.flatten])
    (List.replicate 8 []) rfl [] []
  dsimp only at run ⊢
  rw [Blocks.flatten,List.nil_append,List.nil_append] at run
  rw [leaves,Transcript.pack_spec,Backend.groups_eq]
  exact evalHashes_eq (run.after (leaf_start api f ids pos fit) le_rfl) ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem leaves_eq (api : Backend) (ids : List ℕ) (xs : List Raw) (pos : 0 < width)
    (fit : 8*width < 2^64) (order : ids.Pairwise (· < ·)) (size : width*ids.length = xs.length) :
    let us := leafInputs (unpack width ids (xs.map Serialize.word)) ids
    leaves api ids xs width = some (api.groups us,us) := by
  have h := leaves_symbols api (unpack width ids xs) ids pos fit order.nodup
  rw [symbols_unpack order size pos,Serialize.unpack_eq] at h
  exact h

def calls (api : Backend) : Merkle.Hashing := ⟨leaves api,groups api⟩

theorem verify_eq (api : Backend) {a : Merkle.Request} (ok : Merkle.Shape a)
    (fit : 8*a.width < 2^64) :
    Merkle.verify (calls api) a = some (a.result api) :=
  Merkle.verify_eq ok (fun us _ => groups_eq api us)
    (fun size => leaves_eq api a.ids a.xs ok.pos fit ok.sorted size)

end Hashing

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
