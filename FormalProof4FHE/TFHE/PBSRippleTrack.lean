module
public import FormalProof4FHE.TFHE.PBSRippleFrames
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Ripple
open Double Triple.Dormant Fiber Priority Cascade
open Merge (Key Frame)
open Backward (danger from_keys)
open Revisit (seed clear stopped)
variable (rows : RowLaws stock) (t : Twiddles) {k : ℕ} (hk : k ≤ 2662)
local notation "μ" => Merge.keys rows
local notation "v" => (101/100:ℚ)
local notation "o" => ((0,0) : Op)
set_option exponentiation.threshold 8192

theorem continues (g : ℕ) (a : Key) (z : Frame) (h : problem t k (g+1) a z) :
    problem t k g a z ∨ late t k g a z := by
  apply or_iff_not_imp_left.mpr
  intro h₀
  have ha : clear t z g a := not_not.mp (fun hn => h₀ (Or.inl hn))
  have ht : k ≤ tally t g a z := le_of_not_gt (fun hn => h₀ (Or.inr ⟨ha,hn⟩))
  rcases h with h|h
  · exact ⟨ha,ht,fun hs => h ⟨hs,ha⟩⟩
  exact absurd h.2 (not_lt.mpr (ht.trans (Priority.grow _ _)))

def allowance (k n : ℕ) :=
  Revisit.cost 4800 + Cascade.reserve (k-1) v + geometric k v n

include hk in
theorem long {g : ℕ} (hg : 4800 ≤ g) :
    Backward.mass μ (problem t k g) ≤ allowance k g := by
  induction g, hg using Nat.le_induction with
  | base =>
    refine (Revisit.add rows (fun _ _ => id)).trans ?_
    exact (add_le_add (Revisit.shifts rows t (by decide))
      (low_count rows t hk _ le_rfl)).trans (le_add_of_nonneg_right (geometric_nn _ _ _))
  | succ g hg ih =>
    refine (Revisit.add rows (continues t g)).trans
      ((add_le_add ih (late_count rows t hk g hg)).trans ?_)
    rw [allowance,allowance,add_assoc]
    exact add_le_add le_rfl (increase_cost _ _ (by omega))

include hk in
theorem lost (g : ℕ) : Backward.mass μ (stopped t g) ≤ allowance k g := by
  by_cases hg : 4800 ≤ g
  · exact (Revisit.subset rows (fun _ _ h => Or.inl h)).trans (long rows t hk hg)
  exact ((Revisit.shifts rows t (by omega)).trans (Revisit.grows (by omega : g ≤ 4800))).trans
    ((le_add_of_nonneg_right (reserve_nn _ _ (by norm_num : 0 ≤ v))).trans
      (le_add_of_nonneg_right (geometric_nn _ _ _)))
end Circuit.Ripple
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
