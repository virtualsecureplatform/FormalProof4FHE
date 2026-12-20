module
public import FormalProof4FHE.TFHE.PBSPriorityScore
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Priority
open Double Triple.Dormant Fiber
variable (k : ℕ) (s : Setup stock) (t : Twiddles) (input : ℕ → Cipher)
    (r : RowWords) (R : RingTape)
local notation "D" => fun o => rate s t r (reuse o) (width k) R
local notation "C" => fun W => prior s t input (R,W,r)

def allowance : List Op → ℝ
  | [] => 0
  | o::os => allowance os + (D) o

local notation "A" => allowance k s t r R

theorem width_pos : 0 ≤ width k := by unfold width;positivity

theorem allow_nonneg (os : List Op) : 0 ≤ A os := by
  induction os with
  | nil => exact le_rfl
  | cons o os ih => exact add_nonneg ih (Real.sqrt_nonneg _)

theorem one_score (o : Op) (W : SwitchMasks) : score k ((C) W [o]) = 0 := by
  simp [prior,score,ready]

/-- The second factorial moment uses a weighted average at the later
request, leaving all earlier stalls fixed by the permutation. -/
theorem factorial (os : List Op) (hl : Fiber.linked os) :
    (𝔼 W, score k ((C) W os)) ≤ A os ∧ (𝔼 W, pairs k ((C) W os)) ≤ (A os)^2 := by
  induction os with
  | nil => simp [pairs,prior,score,allowance]
  | cons o os ih =>
    cases os with
    | nil =>
      simp only [pairs,one_score,zero_mul,Fintype.expect_const]
      exact ⟨allow_nonneg _ _ _ _ _ _,sq_nonneg _⟩
    | cons p os =>
      rw [Fiber.linked] at hl
      have h := hl.1.resolve_left (List.cons_ne_nil _ _)
      obtain ⟨ha,hb⟩ := ih hl.2
      have he := unweighted s t input os p o r R (short k) h (width_pos _)
      have hf := weighted s t input os p o r R (short k) h (width_pos _) (score k) (score_nonneg k)
      constructor
      · rw [allowance]
        change (𝔼 W, (score k ((C) W (p::os)) + flag (fires s t input os p o (stalls k) (R,W,r)))) ≤ _
        rw [Finset.expect_add_distrib]
        exact add_le_add ha he
      rw [allowance]
      have hn (W : SwitchMasks) : pairs k ((C) W (o::p::os)) = pairs k ((C) W (p::os)) +
          2 * (score k ((C) W (p::os)) * flag (fires s t input os p o (stalls k) (R,W,r))) :=
        next k _ _
      simp only [hn,Finset.expect_add_distrib,← Finset.mul_expect]
      refine (add_le_add hb (mul_le_mul_of_nonneg_left (hf.trans
        (mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg _))) (by norm_num : (0:ℝ) ≤ 2))).trans ?_
      nlinarith only [sq_nonneg ((D) o)]
end Circuit.Priority
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
