module
public import FormalProof4FHE.TFHE.PBSGreedyCount
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Greedy
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
variable {n : ℕ} (cs : Fin n → Cipher) (j : Fin n)
set_option exponentiation.threshold 18000

variable (I : Finset (Fin n)) (m : ℕ)

theorem picked_eq {ds : Fin n → Cipher} (hm : m ≤ n)
    (h : ∀ i : Fin n, i.val < m → cs i = ds i) : picked cs m = picked ds m := by
  induction m with
  | zero => simp [picked]
  | succ m ih =>
    have hn : m < n := hm
    have hp := ih hn.le (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have he : prior cs (picked cs m) = prior ds (picked ds m) := by
      unfold prior
      rw [←hp]
      exact List.map_congr_left fun i hi => h i (Nat.lt_succ_of_lt (past cs m i (Finset.mem_toList.mp hi)))
    rw [succ cs m hn,succ ds m hn,usable,usable,he,h ⟨m,hn⟩ (Nat.lt_succ_self _),hp]

def stalled := j.val ≠ 0 ∧ (picked cs j.val).card < 5268 ∧
  ¬usable cs j (picked cs j.val)

def factor := 1 + 4 * flag (stalled cs j)
def tally : ℕ → ℝ
  | 0 => 1
  | m+1 => if h : m < n then tally m * factor cs ⟨m,h⟩ else tally m

theorem positive : 0 ≤ tally cs m := by
  induction m with
  | zero => rw [tally];exact zero_le_one
  | succ m ih =>
    rw [tally]
    split
    · exact mul_nonneg ih (add_nonneg zero_le_one (mul_nonneg (by norm_num) (flag_nonneg _)))
    exact ih

theorem stable {ds : Fin n → Cipher} (hm : m ≤ n)
    (h : ∀ i : Fin n, i.val < m → cs i = ds i) : tally cs m = tally ds m := by
  induction m with
  | zero => simp [tally]
  | succ m ih =>
    have hn : m < n := hm
    have he := fun (i : Fin n) (hi : i.val < m) => h i (Nat.lt_succ_of_lt hi)
    have hp := picked_eq cs m hn.le he
    have ht : prior cs (picked cs m) = prior ds (picked ds m) := by
      unfold prior
      rw [←hp]
      exact List.map_congr_left fun i hi => he i (past cs m i (Finset.mem_toList.mp hi))
    rw [tally,tally,dite_eq_left hn,dite_eq_left hn,ih hn.le he]
    rw [factor,factor,stalled,stalled,usable,usable]
    simp only
    rw [ht,h ⟨m,hn⟩ (Nat.lt_succ_self _),hp]
end Circuit.Greedy
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
