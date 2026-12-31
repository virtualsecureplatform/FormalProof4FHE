module
public import FormalProof4FHE.HasteBoots.HayateJointVecCheck
public import FormalProof4FHE.HasteBoots.HayateSwitchBudget

@[expose] public section
/-! Charge sparse authentication once per first-layer group.
This includes a full Merkle path even when the verifier shares nodes. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open Wire Wire.Replay HayateDesign PublicCoin NativeFields
open NativeRootMessage (Digest)
open HayateGoldSix (K)
open Verifier (P)
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024
variable {i : Fin 6} {a : Setup} {q : Plan K} {tail : Route q}
    {l : Plan.Layout (P a i) q} {s : Cursor}
    {m n : ℕ} {api : Backend} {f : Feed} {rest : SetupTail}
    {keys : List Bytes}

theorem flatten_bound (xs : List (List Bytes)) (h : ∀ x ∈ xs, x.length ≤ n) :
    xs.flatten.length ≤ xs.length*n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatten_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih fun _ mem => h _ (List.mem_cons_of_mem _ mem)) (h x List.mem_cons_self)

namespace Layout
variable {v : Layout m} {op : v.Openings} {ids : Fin (stage i).draws → Col i}

theorem per_group {g : Fin v.groups} (ok : v.inspect api op ids g = some keys) :
    keys.length ≤ treeCost (P a i) := by
  unfold inspect Backend.authenticate at ok
  split at ok
  · have bound := (merkle_cost ok).1
    rw [position_order,List.length_map,Finset.length_sort] at bound
    exact bound.trans (Nat.mul_le_mul_left _ (picks_card ids))
  contradiction

theorem charged (ok : v.authenticate api op ids = some keys) :
    keys.length ≤ v.groups * treeCost (P a i) := by
  unfold authenticate at ok
  dsimp only at ok
  split at ok
  · rename_i all
    rw [← Option.some.inj ok]
    refine (flatten_bound (n := treeCost (P a i)) _ ?_).trans_eq ?_
    · intro xs mem
      obtain ⟨g,rfl⟩ := List.mem_ofFn.mp mem
      obtain ⟨ys,h⟩ := Option.isSome_iff_exists.mp (all g)
      rw [h]
      exact per_group h
    rw [List.length_ofFn]
  contradiction

end Layout

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
