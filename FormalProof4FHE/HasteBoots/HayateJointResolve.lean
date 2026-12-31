module
public import FormalProof4FHE.HasteBoots.HayateJointBinding
public import FormalProof4FHE.HasteBoots.HayateSwitchAccepted

@[expose] public section
/-! Bind Directory::resolve to the two SHAKE256 calls for
group and slot. Each group is hashed once and each table contributes
one slot query, regardless of its physical row count. -/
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

def logged (enc : X ↪ Bytes) (log : Log X) (H : Hash) (xs : List Bytes) :=
  ∀ k ∈ xs, ∃ x, enc x = k ∧ ⟨x,H k⟩ ∈ log

theorem logged.stored {xs : List Bytes} (calls : logged enc log H xs)
    (recorded : seen log d) (rest : SetupTail) (free : d.CollisionFree) :
    Stored (frozen enc rest d free) H xs := by
  intro k hk
  obtain ⟨x,rfl,mem⟩ := calls k hk
  exact (HayateDatabase.atKey enc d x).trans (recorded _ mem)

theorem logged.present {xs : List Bytes} (calls : logged enc log H xs)
    (recorded : seen log d) (rest : SetupTail) (free : d.CollisionFree) {x : Bytes}
    (hx : x ∈ xs) :
    (frozen enc rest d free).has x ∧ (frozen enc rest d free).hash x = H x := by
  have eq := calls.stored recorded rest free x hx
  have h : (frozen enc rest d free).hash x = H x := congrArg (fun o => o.getD 0) eq
  exact ⟨eq.trans (congrArg some h.symm),h⟩

def digest (H : Hash) (x : Shape) (slot : Fin (2^32)) :=
  H (slotInput (H (groupInput x)) slot)

def inputs (H : Hash) (x : Shape) (slot : Fin (2^32)) :=
  [groupInput x,slotInput (H (groupInput x)) slot]

theorem logged.bound {x : Shape} {slot : Fin (2^32)}
    (calls : logged enc log H (inputs H x slot))
    (recorded : seen log d) (rest : SetupTail) (free : d.CollisionFree) :
    Bound (frozen enc rest d free) (digest H x slot) x slot := by
  obtain ⟨group,eq⟩ := calls.present recorded rest free (x := groupInput x) (by simp [inputs])
  obtain ⟨entry,h⟩ := calls.present recorded rest free
    (x := slotInput (H (groupInput x)) slot) (by simp [inputs])
  exact ⟨group,by rw [eq]; exact entry,by rw [eq]; exact h⟩

namespace Directory

variable (u : Tables t) (ok : WhirTableSlots.Valid u cap) (fit : cap < 2^64)

def queries (H : Hash) :=
  (List.ofFn (fun g => groupInput (shape u ok fit g))) ++
  (List.ofFn (fun j => slotInput (H (groupInput (shape u ok fit (group u j)))) (u.desc j).slot))

def resolve (H : Hash) :=
  ∀ g s, let j := owner u ok ⟨g,s⟩
         digest H (shape u ok fit g) (u.desc j).slot = u.commit j

theorem query_count (H : Hash) : (queries u ok fit H).length ≤ 2 * t := by
  have eq : (∑ g, WhirTableSlots.count u (rep u g)) = t := by
    simpa only [Fintype.card_sigma,Fintype.card_fin,Group,Slot] using
      Fintype.card_congr (slots u ok)
  have pos (g : Group u) (_ : g ∈ univ) : 1 ≤ WhirTableSlots.count u (rep u g) :=
    Nat.zero_lt_of_lt (WhirTableSlots.own u ok (rep u g)).isLt
  have le := sum_le_sum pos
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one,eq] at le
  simp only [queries,List.length_append,List.length_ofFn]
  omega

theorem resolve.bound (h : resolve u ok fit H)
    (calls : logged enc log H (queries u ok fit H))
    (recorded : seen log d) (rest : SetupTail) (free : d.CollisionFree) :
    resolved u ok fit (frozen enc rest d free) := by
  intro g s
  let j := owner u ok ⟨g,s⟩
  change Bound _ (u.commit j) _ _
  rw [← show digest H (shape u ok fit g) (u.desc j).slot = u.commit j from h g s]
  refine logged.bound (enc := enc) ?_ recorded rest free
  intro k hk
  apply calls
  simp only [inputs,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl
  · exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨g,rfl⟩)
  · refine List.mem_append_right _ (List.mem_ofFn.mpr ⟨j,?_⟩)
    rw [show group u j = g from owner_group u ok ⟨g,s⟩]

end Directory

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
