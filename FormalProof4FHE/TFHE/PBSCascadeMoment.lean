module
public import FormalProof4FHE.TFHE.PBSCascadeStalls
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Cascade
open Double Triple.Dormant Fiber Priority
variable (a k : ℕ) (s : Setup stock) (t : Twiddles) (input : ℕ → Cipher) (r : RowWords)
    (R : RingTape)
local notation "C" => fun W => prior s t input (R,W,r)

theorem moment (os : List Op) (hl : route a os) :
    (𝔼 W, count a k ((C) W os)) ≤ spent k s t r R os ∧
      (𝔼 W, doubleCount a k ((C) W os)) ≤ (spent k s t r R os)^2 := by
  induction os with
  | nil => simp [doubleCount,prior,count,spent]
  | cons o os ih =>
    obtain ⟨ha,hb⟩ := ih hl.1
    have he := bound a k s t input r R os o hl.2 (fun _ => 1) (fun _ => zero_le_one)
    have hf := bound a k s t input r R os o hl.2 (count a k) (count_nn a k)
    simp only [one_mul,Fintype.expect_const] at he
    constructor
    · rw [spent]
      change (𝔼 W, (count a k ((C) W os) + flag (recorded a k s t input r R os o W))) ≤ _
      rw [Finset.expect_add_distrib]
      exact add_le_add ha he
    rw [spent]
    simp only [change_pair,Finset.expect_add_distrib,← Finset.mul_expect]
    refine (add_le_add hb (mul_le_mul_of_nonneg_left (hf.trans
      (mul_le_mul_of_nonneg_right ha (fee_nn _ _ _ _ _ _ _))) (by norm_num : (0:ℝ) ≤ 2))).trans ?_
    nlinarith only [sq_nonneg (fee k s t r R os.length o)]

theorem add_moment {α : Type} [Fintype α] [Nonempty α] {f g : α → ℝ} {u v b : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hb : 0 ≤ b)
    (hf : (𝔼 y, f y ^ 2) ≤ u^2 * b) (hg : (𝔼 y, g y ^ 2) ≤ v^2 * b) :
    (𝔼 y, (f y + g y)^2) ≤ (u+v)^2 * b := by
  have h : (𝔼 y, f y * g y) ≤ u * v * b := by
    apply le_of_sq_le_sq _ (by positivity)
    refine (Smooth.cauchy f g).trans ((mul_le_mul hf hg
      (Finset.expect_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq ?_)
    ring
  have he (y) : (f y + g y)^2 = f y^2 + 2 * (f y * g y) + g y^2 := by ring
  simp only [he,Finset.expect_add_distrib,← Finset.mul_expect]
  linarith only [hf,hg,h]
end Circuit.Cascade
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
