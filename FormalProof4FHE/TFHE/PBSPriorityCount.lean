module
public import FormalProof4FHE.TFHE.PBSPriorityPack
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Priority
open Double Triple.Dormant Fiber
open Pivot (Site Col Slot col)
open Signed (Fingerprint marks fourLinear)

open Pivot (parts)
set_option exponentiation.threshold 8192

theorem sites : Fintype.card Site = 2758 := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  rfl

theorem count (s : Finset Site) (c r : ℝ)
    (w : Site → ℝ) (v : Site → ℕ)
    (hv : ∀ j, (v j:ℝ) ≤ c * (if j ∈ s then r else 1) * w j) :
    (Fintype.card (∀ j, Fin (v j)):ℝ) ≤ c^2758 * r^s.card * ∏ j, w j := by
  have hh : ∏ j, (if j ∈ s then r else 1) = r^s.card := by
    rw [←Finset.prod_filter,Finset.prod_const]
    simp
  rw [Fintype.card_pi,Nat.cast_prod]
  simp only [Fintype.card_fin]
  apply le_trans (Finset.prod_le_prod₀ (fun j _ => Nat.cast_nonneg (v j)) (fun j _ => hv j))
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,sites,hh]

theorem factor (p : Prop) [Decidable p] (s : Finset Slot) :
    (radix p s:ℝ) ≤ (3/2) * (if p then (4:ℝ)/3 else 1) * 2^s.card := by
  have h : s.card ≤ 2 := (Finset.card_le_univ s).trans (by rw [Fintype.card_fin];decide)
  unfold radix Pivot.radix
  generalize s.card = n at *
  by_cases hp : p <;> interval_cases n <;> norm_num [hp]

theorem size (s : Finset Site) (u : Finset Col) :
    (Fintype.card (Data s u):ℝ) ≤ (3/2)^2758 * (4/3)^s.card * 2^u.card := by
  have h := count s (3/2) (4/3)
    (fun j => 2^(parts u j).card)
    (fun j => radix (j ∈ s) (parts u j)) (fun j => factor _ _)
  rw [Finset.prod_pow_eq_pow_sum,Pivot.total_size] at h
  exact h

theorem capacity (s : Finset Site) (u : Finset Col) {m a k : ℕ} (hs : s.card ≤ a)
    (hu : u.card+a ≤ m) (hk : k ≤ a) (hn : k ≤ 2758) :
    (Fintype.card (Data s u):ℝ) ≤ 2^m * (3/2)^(2758-k) := by
  refine (size s u).trans ?_
  have hj := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4/3) hs)
      (by positivity : (0:ℝ) ≤ (3/2)^2758)) (by positivity : (0:ℝ) ≤ 2^u.card)
  refine hj.trans ?_
  have he : (3/2:ℝ)^2758 = (3/2)^(2758-k) * (3/2)^k := by
    rw [←pow_add,Nat.sub_add_cancel hn]
  rw [he,mul_assoc,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hu) (by positivity))
  rw [mul_comm ((2:ℝ)^(u.card+a)),pow_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3/2)
    hk) (by positivity)) ?_
  rw [←mul_assoc,←mul_pow,show (3:ℝ)/2*(4/3) = 2 by norm_num,mul_comm]
end Circuit.Priority
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
