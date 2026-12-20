module
public import FormalProof4FHE.TFHE.PBSCascadeStock
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Cascade
open Double Triple.Dormant Fiber Priority
variable {n a k l : ℕ} {v : ℚ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)
local notation "μ" => stockLaw rows (n+1)
local notation "I" => Signed.interrupted bits t
local notation "H" => Priority.problem k bits t
variable (hc : admissible a l v) (hk : k ≤ 2607)

theorem continues (os : List Op) (p o : Op) (b : Batch (n+1)) (h : H (o::p::os) b) :
    H (p::os) b ∨ later bits t k (p::os) o b := by
  apply or_iff_not_imp_left.mpr
  intro h₀
  have ha : Signed.clear t (secret b.1) (Circuit.inputs bits b.1 b.2.1) b.2.2 (p::os) :=
    Classical.byContradiction (fun h => h₀ (Or.inl h))
  have hh : k ≤ height (prior (secret b.1) t (Circuit.inputs bits b.1 b.2.1) b.2.2 (p::os)) :=
    le_of_not_gt (fun h => h₀ (Or.inr ⟨ha,h⟩))
  rcases h with h|h
  · exact ⟨ha,hh,fun hs => h ⟨hs,ha⟩⟩
  exact absurd h.2 (not_lt.mpr (hh.trans (Priority.grow _ _)))

def geometric (k : ℕ) (v : ℚ) (m : ℕ) := multiplier k v * Priority.budget k m

theorem geometric_nn (k : ℕ) (v : ℚ) (m : ℕ) : 0 ≤ geometric k v m :=
  mul_nonneg (Real.sqrt_nonneg _) (Priority.budget_nonneg _ _)

theorem growth (k : ℕ) (v : ℚ) : Monotone (geometric k v) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (Priority.budget_mono k h) (Real.sqrt_nonneg _)

theorem increase_cost (k : ℕ) (v : ℚ) {m : ℕ} (hm : 1 ≤ m) :
    geometric k v m + cost k v m ≤ geometric k v (m+1) := by
  rw [geometric,geometric,cost,←mul_add]
  exact mul_le_mul_of_nonneg_left (Priority.addition k m hm) (Real.sqrt_nonneg _)

include hc hk
variable {B : ℝ}

theorem past (os : List Op) (hl : route a os) (hg : l ≤ os.length)
    (hb : ∀ y, y <:+ os → y.length ≤ l → (μ).real (Set.ofPred (I y)) ≤ B) :
    (μ).real (Set.ofPred (H os)) ≤ B + reserve (k-1) v + geometric k v os.length := by
  have ha := (of_decide_eq_true hc).2.1
  induction os with
  | nil => simp at hg;omega
  | cons o os ih =>
    rcases hg.eq_or_lt with he|he
    · exact (measureReal_union_le _ _).trans ((add_le_add (hb _ (List.suffix_refl _) he.ge)
        (shortage bits rows t hc hk _ hl hg)).trans (le_add_of_nonneg_right (geometric_nn _ _ _)))
    cases os with
    | nil => simp at he;omega
    | cons p os =>
      have hp := Nat.le_of_lt_succ he
      have hz : readsLast o := hl.2.resolve_left (by simp only [List.length_cons] at *;omega)
      have ht := ih hl.1 hp fun y hy => hb y (hy.trans (List.suffix_cons _ _))
      have hh := later_bound bits rows t hc hk os p o hl.1 hp hz
      refine (measureReal_mono (fun b h => continues bits t os p o b h)).trans
        ((measureReal_union_le _ _).trans ((add_le_add ht hh).trans ?_))
      rw [add_assoc]
      exact add_le_add le_rfl (increase_cost _ _ (by omega : 1 ≤ os.length+1))

theorem interruption (os : List Op) (hl : route a os)
    (hb : ∀ y, y <:+ os → y.length ≤ l → (μ).real (Set.ofPred (I y)) ≤ B) :
    (μ).real (Set.ofPred (I os)) ≤ B + reserve (k-1) v + geometric k v os.length := by
  by_cases hg : l ≤ os.length
  · exact (measureReal_mono (fun _ h => Or.inl h)).trans (past bits rows t hc hk os hl hg hb)
  have hv : 0 ≤ v := zero_le_one.trans (of_decide_eq_true hc).2.2.1
  exact (hb _ (List.suffix_refl _) (by omega)).trans
    ((le_add_of_nonneg_right (reserve_nn _ _ hv)).trans (le_add_of_nonneg_right (geometric_nn _ _ _)))
end Circuit.Cascade
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
