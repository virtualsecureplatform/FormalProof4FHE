module
public import FormalProof4FHE.TFHE.PBSScalarStock
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Ripple
open Double Triple.Dormant Fiber Priority Cascade
variable (a k : ℕ) (s : Setup stock) (t : Twiddles)
    (input : RingTape → ℕ → Cipher) (r : RowWords)
variable {l : ℕ} {v : ℚ}

theorem second (hk : k ≤ 2758) (os : List Op) (hl : route a os) :
    (𝔼 R, 𝔼 W, doubleCount a k (prior s t (input R) (R,W,r) os)) ≤
      duration k os.length ^ 2 * expense (Bundle.price k) :=
  (Finset.expect_le_expect (fun R _ => (moment a k s t (input R) r R os hl).2)).trans (total k s t r hk os)

theorem probability (hc : admissible a l v) (hk : k ≤ 2662)
    (os : List Op) (hm : l ≤ os.length) (hl : route a os) :
    (𝔼 R, 𝔼 W, flag (low k s t (input R) os (R,W,r))) ≤ v * expense (Bundle.price k) := by
  obtain ⟨ha,hh,_,_⟩ := of_decide_eq_true hc
  have hg : k+a+2 ≤ os.length := by omega
  have hp : (1:ℝ) < (os.length-k-a:ℕ) := by
    exact_mod_cast (show 1 < os.length-k-a by omega)
  apply le_of_mul_le_mul_right _ (mul_pos (zero_lt_one.trans hp) (sub_pos.mpr hp))
  rw [mul_right_comm (v:ℝ)]
  refine le_trans ?_ ((second a k s t input r (by omega) os hl).trans
    (mul_le_mul_of_nonneg_right (ratio a k hc hk hm) (expense_nonneg (Bundle.price_pos _).le)))
  simp only [Finset.expect_mul]
  exact Finset.expect_le_expect fun _ _ => Finset.expect_le_expect fun _ _ =>
    detects _ _ _ _ _ _ ha os hg
end Circuit.Ripple
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
