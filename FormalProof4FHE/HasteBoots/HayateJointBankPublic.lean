module
public import FormalProof4FHE.HasteBoots.HayateJointPrepared

@[expose] public section
/-! An honest group of public key tables. The complete projected tree
and the group digest are computed once, independently of the submitted directory. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open Wire Wire.Replay HayateDesign NativeFields
open NativeRootMessage (Digest)
open WhirTableSlots (Tables)
open HayateSide (Memory)
open HayateConsistency (Log seen)
open HayateAffine (Public)
open WhirMultiProof (Raw)
open Directory (Group Slot height width counts shape owner layout)
open HayateLocations (Version)
set_option maxRecDepth 23000
set_option maxHeartbeats 2100000
set_option exponentiation.threshold 1024

namespace PublicRows
variable {X : Type} {enc : X ↪ Bytes} {log : Log X} {d : Memory X}
    {a : Setup} {i : Fin 6} {t cap r m b : ℕ} {H : Hash} {db : Registry}
    {u : Tables t} {ok : WhirTableSlots.Valid u cap} {fit : cap < 2^64}
    {pub : Public (∑ j, u.rows j)}

structure Bank (i : Fin 6) (m b : ℕ) where
  ctx : Digest
  tables : m ≤ 2^32
  rows : b < 2^64
  words : Fin (m*b) → ℕ → Goldilocks

namespace Bank
variable (p : Bank i m b)

def matrix : Matrix i (m*b) := fun j r => p.words r j.val

def sizes : List Raw := List.replicate m ⟨b,p.rows⟩

def slot (j : Fin m) : Fin (2^32) := ⟨j.val,j.isLt.trans_le p.tables⟩

def header (a : Setup) (H : Hash) : Shape :=
  ⟨p.ctx,commit a H p.matrix,p.sizes⟩

def tags (a : Setup) (H : Hash) (j : Fin m) := digest H (p.header a H) (p.slot j)

def queries (a : Setup) (H : Hash) : List Bytes :=
  calls a H p.matrix ++ groupInput (p.header a H) ::
    List.ofFn (fun j => slotInput (H (groupInput (p.header a H))) (p.slot j))

theorem cost (a : Setup) (H : Hash) :
    (p.queries a H).length = 2 * (stage i).N + m := by
  rw [queries,List.length_append,List.length_cons,List.length_ofFn]
  have := count a H p.matrix
  omega

theorem tree_logged (known : logged enc log H (p.queries a H)) :
    logged enc log H (calls a H p.matrix) :=
  fun _ h => known _ (List.mem_append_left _ h)

theorem tag_logged (known : logged enc log H (p.queries a H)) (j : Fin m) :
    logged enc log H (inputs H (p.header a H) (p.slot j)) := by
  intro k h
  apply known
  apply List.mem_append_right
  simp only [inputs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact List.mem_cons_self
  exact List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨j,rfl⟩)

end Bank

end PublicRows

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
