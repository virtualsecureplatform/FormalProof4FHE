module
public import FormalProof4FHE.HasteBoots.HayateJointResolve
public import FormalProof4FHE.HasteBoots.HayateJointPool
public import FormalProof4FHE.HasteBoots.HayateSwitchHonestRoot

@[expose] public section
/-! The public key pinning obligation follows from one logged
slot commitment per key group and the logged public tree. Non-key
groups need no complete tree or honest encoding. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open Wire Wire.Replay HayateDesign NativeFields
open NativeRootMessage (Digest)
open WhirTableSlots (Tables)
open HayateSide (Memory)
open HayateConsistency (Log seen)
open HayateDatabase (cache)
open Wire.Replay.Honest (Stored tree root)
open HayateGoldSix (K)
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 1024

variable {X : Type} {enc : X ↪ Bytes} {log : Log X} {d : Memory X}
    {a : Setup} {i : Fin 6} {t cap r : ℕ} {H : Hash}

namespace PublicRows

open WhirMultiProof (Raw)
open HayateAffine (Public)

def columns (a : Setup) (u : Matrix i r) (j : ℕ) : Column r :=
  let pos := ((params i).1.trans_le (params i).2.1)
  fun k => gold (encoded liveRoots a i u ⟨j % (stage i).N,Nat.mod_lt _ pos⟩ k)

def calls (a : Setup) (H : Hash) (u : Matrix i r) :=
  Honest.tree H (columns a u) (stage i).N.log2

def commit (a : Setup) (H : Hash) (u : Matrix i r) :=
  Honest.root H (columns a u) (stage i).N.log2

theorem count (a : Setup) (H : Hash) (u : Matrix i r) :
    (calls a H u).length + 1 = 2 * (stage i).N := by
  rw [calls,Honest.length,pow_succ,← Honest.size,Nat.mul_comm]

theorem original {l : Layout r} {g : Fin l.groups} {u : Matrix i (l.width g)}
    (built : logged enc log H (calls a H u)) (same : l.root g = commit a H u)
    (recorded : seen log d) (rest : SetupTail) (free : d.CollisionFree)
    (j : Col i) (k : Fin (l.width g)) :
    l.source i (frozen enc rest d free).cache j (l.index ⟨g,k⟩) =
      baseCode liveRoots a i j (fun h => u h k) := by
  rw [Layout.committed (i := i) (built.stored recorded rest free) same j k]
  simp only [columns,gold_eq,Nat.mod_eq_of_lt j.isLt]
  rfl

variable {u : Tables t} {ok : WhirTableSlots.Valid u cap} {fit : cap < 2^64}
open Directory (Group layout shape owner)

def groupKey (a : Setup) (i : Fin 6) (u : Tables t) (ok : WhirTableSlots.Valid u cap)
    (H : Hash) (enc : X ↪ Bytes) (log : Log X) (pub : Public (∑ j, u.rows j))
    (g : Group u) :=
  let l := layout u ok
  ∃ (msg : Matrix i (l.width g)) (ctx : Digest) (counts : List Raw)
    (slot : Fin (2^32)) (s : Fin (WhirTableSlots.count u (Directory.rep u g))),
    let x : Shape := ⟨ctx,commit a H msg,counts⟩
    u.commit (owner u ok ⟨g,s⟩) = digest H x slot ∧ logged enc log H (inputs H x slot) ∧
      logged enc log H (calls a H msg) ∧
      ∀ k x, pub (l.index ⟨g,k⟩) = some x → ∀ h, msg h k = x h.val

/-- Public table authentication is used only on the collision-free branch of
the database experiment. A conflicting directory need not identify the
actual public matrix until this branch is known. -/
def trusted (a : Setup) (i : Fin 6) (u : Tables t) (ok : WhirTableSlots.Valid u cap)
    (H : Hash) (enc : X ↪ Bytes) (log : Log X) (pub : Public (∑ j, u.rows j)) :=
  ∀ {d : Memory X}, seen log d → d.CollisionFree →
    ∀ g k x, pub ((layout u ok).index ⟨g,k⟩) = some x → groupKey a i u ok H enc log pub g

theorem trusted.of_groups {pub : Public (∑ j, u.rows j)}
    (all : ∀ g k x, pub ((layout u ok).index ⟨g,k⟩) = some x → groupKey a i u ok H enc log pub g) :
    trusted a i u ok H enc log pub := fun _ _ => all

theorem pinned {pub : Public (∑ j, u.rows j)}
    (checked : Directory.resolve u ok fit H)
    (resolved : logged enc log H (Directory.queries u ok fit H))
    (known : trusted a i u ok H enc log pub)
    (recorded : seen log d) (rest : SetupTail) (free : d.CollisionFree) :
    Circuit.pinned a i ((layout u ok).source i (frozen enc rest d free).cache) pub := by
  intro j x hx k
  obtain ⟨⟨g,h⟩,rfl⟩ := (layout u ok).index.surjective j
  obtain ⟨msg,ctx,counts,slot,s,eq,tag,tree,atRow⟩ := known recorded free g h x hx
  have bound := Directory.resolve.bound u ok fit checked resolved recorded rest free g s
  have anchor := tag.bound recorded rest free
  rw [← eq] at anchor
  have matchRoot : (layout u ok).root g = commit a H msg :=
    congrArg Shape.tree (bound.unique anchor).1
  rw [original tree matchRoot recorded rest free k h,funext (atRow h x hx)]

end PublicRows

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
