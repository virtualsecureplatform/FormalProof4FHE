module
public import FormalProof4FHE.HasteBoots.HayateJointBankAt

@[expose] public section
/-! Use a single honestly prepared group for all its public rows.
The submitted proof does not determine which public matrix is committed. -/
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

namespace Bank
variable (p : Bank i m b) {g : Group u} {x : ℕ → Goldilocks}

def reindex {n : ℕ} (eq : n = m*b) : Matrix i n :=
  fun j k => p.matrix j (k.cast eq)

theorem reindexed {n : ℕ} (eq : n = m*b) (a : Setup) (H : Hash) :
    commit a H (p.reindex eq) = commit a H p.matrix ∧
    calls a H (p.reindex eq) = calls a H p.matrix := by
  subst n
  exact ⟨rfl,rfl⟩

theorem group_checked (auth : Directory.resolved u ok fit db)
    (built : p.certified db a H) (known : logged enc log H (p.queries a H))
    (placed : p.labels a H u pub)
    (r : Fin ((layout u ok).width g))
    (marked : pub ((layout u ok).index ⟨g,r⟩) = some x) :
    groupKey a i u ok H enc log pub g := by
  obtain ⟨eq,_,s,idx,tag⟩ := p.match_row auth built r (placed _ _ marked)
  have same := p.reindexed eq a H
  refine ⟨p.reindex eq,p.ctx,p.sizes,p.slot idx,s,?_,?_,?_,?_⟩
  · rw [same.1]
    exact tag
  · rw [same.1]
    exact p.tag_logged known idx
  · rw [same.2]
    exact p.tree_logged known
  intro k v mark j
  obtain ⟨_,h,_⟩ := p.match_row auth built k (placed _ _ mark)
  rw [h]
  rfl

theorem certified_of_log (known : logged enc log H (p.queries a H))
    (record : seen log d) (rest : SetupTail) (free : d.CollisionFree) :
    p.certified (frozen enc rest d free) a H :=
  fun j => (p.tag_logged known j).bound record rest free

end Bank

end PublicRows

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
