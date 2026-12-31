module
public import FormalProof4FHE.HasteBoots.HayateJointBankPlaces

@[expose] public section
/-! The honest public banks determine all authenticated rows on the
collision-free branch. No hypothesis about the proof's group permutation is needed. -/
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

open HayateParentBytes (Primary Secondary direct)
open HayateParentRoots (flatten block switchBlock)
open HayateStatementWords (Key)
open HayateSetupBytes (Roots)
open HayateGeometry (Rotation Switching)
open HayateReadRows (Plan)
open HayatePackedPublic (main key Region)
open HayateLocations (keyCount)
variable {k : ℕ} {v : Version} {plan : HayateReadRows.Plan r}
    {x : Primary v k} {y : Secondary v k} {pk : HayateStatementWords.Key}

theorem Bank.trusted (p : Bank i m b)
    (done : Directory.resolve u ok fit H)
    (loggedDir : logged enc log H (Directory.queries u ok fit H))
    (fresh : logged enc log H (p.queries a H))
    (labels : p.labels a H u pub) : PublicRows.trusted a i u ok H enc log pub := by
  intro d record free g r value h
  let rest : SetupTail := fun _ => []
  exact p.group_checked (Directory.resolve.bound u ok fit done loggedDir record rest free)
    (p.certified_of_log fresh record rest free) fresh labels r h

variable {u : Tables plan.count} {ok : WhirTableSlots.Valid u cap} {fit : cap < 2^64}

theorem blind_labels {d : Roots 2} (geom : HayateGeometry.Rotation v k plan)
    (rows : u.rows = plan.layout.rows)
    (size : (∑ j, u.rows j) = HayateLocations.count v k)
    (order : HayateParentRoots.rotation x d = List.ofFn u.commit)
    (publicKey : honest a H pk x) :
    (blindBank x.1.2.1 pk).labels a H u
      (assign size (HayatePackedBlindKey.pub v k pk.blind)) := by
  have addr := blind_area geom rows x
  unfold HayateParentRoots.rotation at order
  rw [publicKey.1] at order
  exact Bank.region _ size _ order.symm addr (by decide)

theorem switch_labels {d : Roots 12} (geom : HayateGeometry.Switching k plan)
    (rows : u.rows = plan.layout.rows) (size : (∑ j, u.rows j) = keyCount k)
    (order : HayateParentRoots.switching y d = List.ofFn u.commit)
    (publicKey : honest a H pk x) (repeatKey : y.1 = x.1.2.2) :
    (switchBank x.1.2.2.1 pk).labels a H u
      (assign size (HayatePackedSwitching.pub v k pk.switching)) := by
  have addr := switch_area geom rows y
  unfold HayateParentRoots.switching at order
  rw [repeatKey,publicKey.2] at order
  exact Bank.region _ size _ order.symm addr (by decide)

end PublicRows

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
