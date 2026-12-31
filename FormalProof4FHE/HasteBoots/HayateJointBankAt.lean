module
public import FormalProof4FHE.HasteBoots.HayateJointBankShape

@[expose] public section
/-! Resolve a public row in the submitted group permutation. Digest
binding determines both the honest group shape and the exact slot. -/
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

theorem locate {tab tab' : Fin t} {j : Fin (u.rows tab)} {j' : Fin (u.rows tab')}
    (eq : WhirTableRows.offset u.rows tab + j.val =
      WhirTableRows.offset u.rows tab' + j'.val) :
    tab = tab' ∧ j.val = j'.val := by
  have same : (⟨tab,j⟩ : Σ h, Fin (u.rows h)) = ⟨tab',j'⟩ := by
    apply (finSigmaFinEquiv (n := u.rows)).injective
    apply Fin.ext
    exact (WhirTableRows.global_offset u tab j).trans
      (eq.trans (WhirTableRows.global_offset u tab' j').symm)
  exact ⟨congrArg Sigma.fst same,congrArg (fun a => a.2.val) same⟩

def certified (db : Registry) (a : Setup) (H : Hash) :=
  ∀ j, Bound db (p.tags a H j) (p.header a H) (p.slot j)

theorem match_row (auth : Directory.resolved u ok fit db) (built : p.certified db a H)
    (r : Fin ((layout u ok).width g))
    (marked : p.marked a H u ((layout u ok).index ⟨g,r⟩) x) :
    ∃ eq : (layout u ok).width g = m*b,
      x = p.words (r.cast eq) ∧
      ∃ (s : Fin (WhirTableSlots.count u (Directory.rep u g))) (idx : Fin m),
        u.commit (owner u ok ⟨g,s⟩) = p.tags a H idx := by
  obtain ⟨⟨s,j⟩,rfl⟩ := (finSigmaFinEquiv (n := height u ok g)).surjective r
  obtain ⟨tab,localRow,idx,pos,digest,word⟩ := marked
  have same := locate (u := u) (tab := owner u ok ⟨g,s⟩) (tab' := tab) (j := j) (j' := localRow)
    ((Directory.offset u ok g s j).symm.trans pos)
  have tag : u.commit (owner u ok ⟨g,s⟩) = p.tags a H idx :=
    (congrArg u.commit same.1).trans digest
  have h := built idx
  rw [← tag] at h
  obtain ⟨matched,slot⟩ := (auth g s).unique h
  have rank : s.val = idx.val :=
    (Directory.owner_slot u ok ⟨g,s⟩).symm.trans (congrArg Fin.val slot)
  refine ⟨p.extent matched,word _ ?_,s,idx,tag⟩
  exact (p.position matched s j).trans (by rw [rank,same.2])

end Bank

end PublicRows

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
