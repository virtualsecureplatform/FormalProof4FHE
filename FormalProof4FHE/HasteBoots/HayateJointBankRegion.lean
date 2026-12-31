module
public import FormalProof4FHE.HasteBoots.HayateJointBankGroup
public import FormalProof4FHE.HasteBoots.HayatePackedPublic

@[expose] public section
/-! Locate each public word by its global row. The commitment
registry lists full tables while a packed public region lists their individual rows. -/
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

open HayatePackedPublic (Region)

def placed (u : Tables t) (area : Region r (m*b)) (start : ℕ) :=
  ∀ j : Fin m, ∃ tab : Fin t,
    tab.val = start+j.val ∧ u.rows tab = b ∧
      WhirTableRows.offset u.rows tab = area.start + j.val*b

theorem position_tag {pre post : List Digest}
    (order : List.ofFn u.commit = pre ++ List.ofFn (p.tags a H) ++ post)
    {tab : Fin t} {j : Fin m} (pos : tab.val = pre.length+j.val) :
    u.commit tab = p.tags a H j := by
  have hj : tab.val < (pre ++ List.ofFn (p.tags a H)).length := by
    rw [List.length_append,List.length_ofFn,pos]
    exact Nat.add_lt_add_left j.isLt _
  have eq := congrArg (fun l => l[tab.val]?) order
  rw [List.getElem?_ofFn,List.getElem?_append_left hj,
    List.getElem?_append_right (by omega : pre.length ≤ tab.val),
    show tab.val - pre.length = j.val by omega,List.getElem?_ofFn] at eq
  simpa only [dite_eq_left tab.isLt,dite_eq_left j.isLt,Option.some.injEq] using eq

theorem region (size : (∑ j, u.rows j) = r) (area : Region r (m*b))
    {pre post : List Digest}
    (order : List.ofFn u.commit = pre ++ List.ofFn (p.tags a H) ++ post)
    (active : placed u area pre.length) (pos : 0 < b) :
    p.labels a H u (assign size (area.assign p.words)) := by
  intro row word label
  simp only [assign,Region.assign,Fin.val_cast] at label
  split at label
  · rename_i inside
    let n := row.val - area.start
    have range : n < m*b := by unfold n;omega
    let j : Fin m := ⟨n / b,(Nat.div_lt_iff_lt_mul pos).mpr range⟩
    obtain ⟨tab,addr,height,base⟩ := active j
    let k : Fin (u.rows tab) := ⟨n % b,by rw [height];exact Nat.mod_lt _ pos⟩
    have eq : j.val*b + k.val = n := by
      rw [Nat.mul_comm];exact Nat.div_add_mod n b
    refine ⟨tab,k,j,by rw [base,Nat.add_assoc,eq];unfold n;omega,
      p.position_tag order addr,?_⟩
    intro r hr
    have hr' : r = (⟨n,range⟩ : Fin (m*b)) := Fin.ext (hr.trans eq)
    rw [hr']
    exact (Option.some.inj label).symm
  contradiction

end Bank

end PublicRows

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
