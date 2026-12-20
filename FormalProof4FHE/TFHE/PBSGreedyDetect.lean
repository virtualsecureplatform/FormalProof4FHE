module
public import FormalProof4FHE.TFHE.PBSGreedyStable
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

theorem lower (hm : m ≤ n) (hh : (picked cs m).card < 5268) :
    5^(m-1-(picked cs m).card) ≤ tally cs m := by
  induction m with
  | zero => simp [tally]
  | succ m ih =>
    have hn : m < n := hm
    let i : Fin n := ⟨m,hn⟩
    have he : i ∉ picked cs m := fun h => (Nat.lt_irrefl m) (past cs m i h)
    have hp : 1 ≤ factor cs i := le_add_of_nonneg_right (mul_nonneg (by norm_num) (flag_nonneg _))
    rw [succ cs m hn] at hh ⊢
    rw [tally,dite_eq_left hn]
    by_cases ha : usable cs i (picked cs m)
    · rw [ite_eq_left ha,Finset.card_insert_of_notMem he] at hh ⊢
      rw [show m+1-1-((picked cs m).card+1) = m-1-(picked cs m).card by omega]
      exact (ih hn.le (by omega)).trans (le_mul_of_one_le_right (positive cs m) hp)
    rw [ite_eq_right ha] at hh ⊢
    by_cases hz : m = 0
    · subst m
      simpa only [tally,show 0+1-1=0 from rfl,Nat.zero_sub,pow_zero,one_mul] using hp
    have hu : factor cs i = 5 := by
      rw [factor,flag_true (show stalled cs i from ⟨hz,hh,ha⟩)]
      norm_num
    rw [hu]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (ih hn.le hh) (by norm_num : (0:ℝ) ≤ 5))
    rw [←pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (by omega)

def short := count cs < 5268

theorem detects (h : short cs) : 5^(n-5268) ≤ tally cs n := by
  refine le_trans ?_ (lower cs n le_rfl h)
  unfold short count at h
  exact pow_le_pow_right₀ (by norm_num) (by omega)
end Circuit.Greedy
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
