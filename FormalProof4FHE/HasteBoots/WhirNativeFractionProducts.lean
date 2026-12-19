module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionBounds

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionProducts
open WhirNativeFractionCost (sumBefore sumBeforeRange pairs suffixSum roundProducts
    layerProducts layerCount treeProducts writerProducts claimProducts rounds)
noncomputable section

theorem sumAdd (f g : ℕ → ℕ) (n : ℕ) :
    sumBefore (fun k => f k + g k) n = sumBefore f n + sumBefore g n := by
  simp only [sumBeforeRange,Finset.sum_add_distrib]

theorem claimSteps (k : ℕ) :
    sumBefore (fun i => if i = 0 then 3 else 6) (k+1) = 3 + 6*k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sumBefore,ih,ite_eq_right (Nat.succ_ne_zero _)]; omega

def layerCharge (n b k : ℕ) := layerProducts b k (decide (k+1 = n)) + (3+6*k)

theorem counted (n b k : ℕ) :
    2^(k-1)-1 + sumBefore
      (fun i => roundProducts b k (decide (k+1 = n)) i + (if i = 0 then 3 else 6)) (k+1) =
    layerCharge n b k := by
  rw [layerCharge,layerCount,suffixSum,sumAdd,claimSteps,sumBeforeRange,Nat.add_assoc]

theorem finSum (n : ℕ) (f : ℕ → ℕ) :
    ((List.finRange n).map (fun j => f j.val)).sum = sumBefore f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ_last,List.map_append,List.sum_append,List.map_map,sumBefore]
    change ((List.finRange n).map (fun j => f j.val)).sum + (f n + 0) = _
    rw [ih,Nat.add_zero]

theorem claimTotal (n : ℕ) :
    sumBefore (fun k => 3+6*k) n = claimProducts n ∧ n ≤ rounds n := by
  unfold claimProducts rounds
  induction n with
  | zero => exact ⟨rfl,le_rfl⟩
  | succ n ih =>
    simp only [sumBefore]
    omega

theorem products (n b : ℕ) (pos : 0 < n) :
    treeProducts n b + ((List.finRange n).map fun j => layerCharge n b j.val).sum =
      writerProducts n b + claimProducts n := by
  rw [finSum]
  unfold layerCharge
  rw [sumAdd,(claimTotal n).1,← Nat.add_assoc]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  have all : sumBefore (fun i => layerProducts b i (decide (i+1 = k+1))) k =
      sumBefore (fun i => layerProducts b i false) k := by
    rw [sumBeforeRange,sumBeforeRange]
    apply Finset.sum_congr rfl
    intro i hi
    have lt := Finset.mem_range.mp hi
    rw [decide_eq_false (show i+1 ≠ k+1 by omega)]
  rw [sumBefore,all,decide_eq_true rfl,writerProducts,Nat.succ_sub_one,Nat.add_assoc
    (treeProducts _ _) (sumBefore _ k)]

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionProducts
