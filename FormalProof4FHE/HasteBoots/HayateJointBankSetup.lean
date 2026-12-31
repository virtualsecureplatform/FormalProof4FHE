module
public import FormalProof4FHE.HasteBoots.HayateJointBankRegion
public import FormalProof4FHE.HasteBoots.HayatePackedCertificates
public import FormalProof4FHE.HasteBoots.HayatePublicClaim

@[expose] public section
/-! Public NTT key banks for the 16 rotation tables and the 13
switching tables. These inputs are fixed before processing a proof. -/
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

def blindBank (ctx : Digest) (pk : HayateStatementWords.Key) : Bank 2 16 6 :=
  ⟨ctx,by decide,by decide,HayatePackedBlindKey.words pk.blind⟩

def switchBank (ctx : Digest) (pk : HayateStatementWords.Key) : Bank 0 13 1 :=
  ⟨ctx,by decide,by decide,HayatePackedSwitching.words pk.switching⟩

def honest (a : Setup) (H : Hash) (pk : HayateStatementWords.Key) (x : Primary v k) :=
  x.1.1 = (blindBank x.1.2.1 pk).tags a H ∧
  x.1.2.2.2 = (switchBank x.1.2.2.1 pk).tags a H

def build (a : Setup) (H : Hash) (pk : HayateStatementWords.Key)
    (left right : Digest) :=
  (blindBank left pk).queries a H ++ (switchBank right pk).queries a H

theorem count_both (a : Setup) (H : Hash) (pk : HayateStatementWords.Key)
    (left right : Digest) :
    (build a H pk left right).length = 2113565 := by
  rw [build,List.length_append,Bank.cost,Bank.cost]
  decide +kernel

theorem prefix_main (x : Primary v k) :
    (flatten (block x)).length = (if direct v k then 18 else HayateGeometry.stride v*k) := by
  rw [HayateParentRoots.length _ _ (HayateParentRoots.block_length x)]
  by_cases solo : direct v k
  · rw [ite_eq_left solo,ite_eq_left solo,solo.2,mul_one]
  rw [ite_eq_right solo,ite_eq_right solo]

theorem prefix_key (y : Secondary v k) :
    (flatten (switchBlock y)).length = (if direct v k then 14 else 26*k) := by
  rw [HayateParentRoots.length _ _ (HayateParentRoots.switch_length y)]
  by_cases solo : direct v k
  · rw [ite_eq_left solo,ite_eq_left solo,solo.2,mul_one]
  rw [ite_eq_right solo,ite_eq_right solo]

end PublicRows

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
