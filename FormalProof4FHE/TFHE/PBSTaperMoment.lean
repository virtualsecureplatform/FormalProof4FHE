module
public import FormalProof4FHE.TFHE.PBSTaperBound
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Taper
open Double Triple.Dormant Fiber Priority
variable (a k : ℕ) (s : Setup stock) (t : Twiddles) (input : ℕ → Cipher) (r : RowWords)
    (R : RingTape)
open Cascade (route stall)
local notation "C" => fun W => prior s t input (R,W,r)
open Cascade (spent fee fee_nn duration)

def score : List Cipher → ℝ
  | [] => 0
  | x::cs => score cs + add a k cs x

def pairs : List Cipher → ℝ
  | [] => 0
  | x::cs => pairs cs + 2 * (score a k cs * add a k cs x)

theorem score_nn (cs : List Cipher) : 0 ≤ score a k cs := by
  induction cs with
  | nil => exact le_rfl
  | cons x cs ih => exact add_nonneg ih (add_nn _ _ _ _)

theorem moment (os : List Op) (hl : route a os) :
    (𝔼 W, score a k ((C) W os)) ≤ spent k s t r R os ∧
      (𝔼 W, pairs a k ((C) W os)) ≤ (spent k s t r R os)^2 := by
  induction os with
  | nil => simp [score,pairs,prior,spent]
  | cons o os ih =>
    obtain ⟨ha,hb⟩ := ih hl.1
    have he := bound a k s t input r R os o hl.2 (fun _ => 1) (fun _ => zero_le_one)
    have hf := bound a k s t input r R os o hl.2 (score a k) (score_nn a k)
    simp only [one_mul,Fintype.expect_const] at he
    constructor
    · rw [spent]
      simp only [prior,score,Finset.expect_add_distrib]
      exact add_le_add ha he
    rw [spent]
    simp only [prior,pairs,Finset.expect_add_distrib,← Finset.mul_expect]
    refine (add_le_add hb (mul_le_mul_of_nonneg_left (hf.trans
      (mul_le_mul_of_nonneg_right ha (fee_nn _ _ _ _ _ _ _))) (by norm_num : (0:ℝ) ≤ 2))).trans ?_
    nlinarith only [sq_nonneg (fee k s t r R os.length o)]

theorem second (hk : k ≤ 2758) (os : List Op) (hl : route a os) :
    (𝔼 R, 𝔼 W, pairs a k (prior s t input (R,W,r) os)) ≤
      duration k os.length ^ 2 * expense (Bundle.price k) :=
  (Finset.expect_le_expect (fun R _ => (moment a k s t input r R os hl).2)).trans
    (Cascade.total k s t r hk os)
end Circuit.Taper
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
