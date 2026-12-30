module
public import FormalProof4FHE.HasteBoots.HayateSwitchHashPaths

@[expose] public section
/-! The leaf loop traverses the full list of opened columns, carrying
both the digest vector and the input log. Either branch leaves exactly
eight buffers for the next iteration. -/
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


def rowState (f : ℕ → Column width) (gs : List (List ℕ)) (buf : List Message)
    (hs : List Digest) (t : List Message) : State :=
  ⟨width,hs,t,buf,gs.map fun ids => (ids,symbols f ids)⟩

theorem row_path (api : Backend) (f : ℕ → Column width) (pos : 0 < width)
    (ids : List ℕ) (nd : ids.Nodup) (gs : List (List ℕ)) (buf : List Message)
    (hs : List Digest) (t : List Message) (cap : buf.length = 8) :
    let us := leafInputs (Serialize.columns f) ids
    ∃ k ≤ 98, ∃ bs : List Message, bs.length = 8 ∧
      LeafPath api ((rowState f (ids::gs) buf hs t).frame 16) k
        ((rowState f gs bs (hs ++ us.map api.hash) (t ++ us)).frame 16) := by
  let s := rowState f gs buf hs t
  let g := (ids,symbols f ids)
  have same : work s.w g = ids.map fun i => (i,List.ofFn (f i)) := work_eq pos f nd
  have len : (work s.w g).length = g.1.length := by rw [same,List.length_map]
  have size : ∀ x ∈ work s.w g, x.2.length = s.w := by
    rw [same]
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact List.length_ofFn
  have res := chunk_path api s g cap len size
  have messages : (work s.w g).map item = leafInputs (Serialize.columns f) ids := by
    rw [same,List.map_map]
    simp [Function.comp_def,item,leafInputs,message_eq,Serialize.columns]
  dsimp only at res
  rw [messages] at res
  exact res

theorem rows (api : Backend) (f : ℕ → Column width) (pos : 0 < width) (gs : List (List ℕ))
    (nd : gs.flatten.Nodup) (buf : List Message) (cap : buf.length = 8)
    (hs : List Digest) (t : List Message) :
    let us := leafInputs (Serialize.columns f) gs.flatten
    LeafTotal api ((rowState f gs buf hs t).frame 16) (98*gs.length+4)
      (post (hs ++ us.map api.hash) (t ++ us)) := by
  induction gs generalizing buf hs t with
  | nil =>
    simp only [List.flatten_nil,leafInputs,List.map_nil,List.append_nil]
    exact Code.Total.returned (v := .custom (.hashes hs)) (s := t) (fun _ => rfl) ⟨rfl,rfl⟩
  | cons g gs ih =>
    rw [List.flatten_cons,List.nodup_append] at nd
    obtain ⟨k,hk,bs,size,path⟩ := row_path api f pos g nd.1 gs buf hs t cap
    have tail := ih nd.2.1 bs size (hs ++ (leafInputs (Serialize.columns f) g).map api.hash) (t ++ leafInputs (Serialize.columns f) g)
    dsimp only at tail ⊢
    have eq : leafInputs (Serialize.columns f) (g::gs).flatten = leafInputs (Serialize.columns f) g ++ leafInputs (Serialize.columns f) gs.flatten := by
      simp [leafInputs]
    rw [eq,List.map_append,← List.append_assoc,← List.append_assoc,List.length_cons]
    exact tail.after path (by omega)

end Hashing

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
