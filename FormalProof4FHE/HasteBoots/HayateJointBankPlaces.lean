module
public import FormalProof4FHE.HasteBoots.HayateJointBankSetup

@[expose] public section
/-! The public key intervals in the packed circuit agree with the
physical row starts in both single-gate and batched directories. -/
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

theorem blind_area {u : Tables plan.count} (geom : HayateGeometry.Rotation v k plan)
    (rows : u.rows = plan.layout.rows) (x : Primary v k) :
    Bank.placed (m := 16) (b := 6) u (main v k) (flatten (block x)).length := by
  rw [prefix_main]
  intro j
  let before := if direct v k then 18 else HayateGeometry.stride v*k
  have fits : before + j.val < plan.count := by
    rw [geom.count,HayateGeometry.tables]
    unfold before
    split
    · rename_i single
      rw [single.1,single.2,HayateGeometry.stride]
      omega
    omega
  refine ⟨⟨_,fits⟩,rfl,?_,?_⟩
  · rw [rows,geom.rows]
    change HayateGeometry.height v k (before+j.val) = 6
    by_cases single : direct v k
    · obtain ⟨rfl,rfl⟩ := single
      simp [before,direct,HayateGeometry.height,HayateGeometry.duplicated]
      omega
    simp only [before,ite_eq_right single]
    unfold direct at single
    simp only [HayateGeometry.height,HayateGeometry.duplicated,ite_eq_right single,
      Nat.not_lt_of_ge (Nat.le_add_right _ _),false_and,ite_false]
  rw [rows,geom.offset]
  change HayateGeometry.start v k (before+j.val) = (main v k).start + j.val*6
  by_cases single : direct v k
  · obtain ⟨rfl,rfl⟩ := single
    simp [before,direct,HayateGeometry.start,main]
    split_ifs <;> omega
  simp only [before,ite_eq_right single]
  unfold direct at single
  simp only [HayateGeometry.start,main,ite_eq_right single,
    ite_eq_right (Nat.not_lt_of_ge (Nat.le_add_right _ _))]
  omega

theorem switch_area {u : Tables plan.count} (geom : HayateGeometry.Switching k plan)
    (rows : u.rows = plan.layout.rows) (y : Secondary v k) :
    Bank.placed (m := 13) (b := 1) u (key v k) (flatten (switchBlock y)).length := by
  rw [prefix_key]
  intro j
  let before := if direct v k then 14 else 26*k
  have fits : before + j.val < plan.count := by
    rw [geom.count,keyCount]
    unfold before
    split
    · rename_i single
      rw [single.2]
      omega
    omega
  refine ⟨⟨_,fits⟩,rfl,by rw [rows,plan.layout.single geom.mode],?_⟩
  rw [rows]
  simp only [WhirTableRows.offset,plan.layout.single geom.mode,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul,mul_one]
  rfl

end PublicRows

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
