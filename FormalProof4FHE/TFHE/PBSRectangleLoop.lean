module
public import FormalProof4FHE.TFHE.PBSRectangleTwins
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Rectangle
open Double Triple.Dormant Fiber Smooth
def decode (u : Bool → ZMod 2) (positive : Bool) : ℤ :=
  if u false = 1 then (if positive then 1 else -1) else (if u true = 1 then -2 else 0)

theorem decoded (z : ℤ) (h : -2 ≤ z ∧ z < 2) :
    decode (bit z) (decide (0 < z)) = z := by
  obtain ⟨hl,hh⟩ := h
  interval_cases z <;> decide +kernel

abbrev Signs := Suffix → Fin 7 → Bool

def center (m : Marks) (s : Signs) (i : Suffix) :=
  ∑ r, decode (m i r) (s i r) * Words.gadget 2 7 r

theorem signs (x : Space) (m : Marks) (h : label x x = m) :
    ∃ s : Signs, ∀ i, center m s i = expandedWord (pair x x i) 2 7 := by
  subst m
  refine ⟨fun i r => decide (0 < signedDigit 2 7 (pair x x i) r),fun i => ?_⟩
  rw [center,←signedDigit_sum]
  exact Finset.sum_congr rfl fun r _ => congrArg (· * Words.gadget 2 7 r)
    (decoded _ (digit_interval (pair x x i) r))

theorem diagonal (f : Suffix → ℤ) :
    (𝔼 x, flag (strip f x x)) ≤ 1/2^5426 := by
  refine le_trans ?_ (window_bound true (fun i => 175616 - f i))
  apply Finset.expect_le_expect
  intro x _
  apply monoFlag
  intro h i
  simp only [factor,↓reduceIte,two_mul,←sub_sub]
  exact h i

set_option exponentiation.threshold 8192
theorem all_signs (m : Marks) :
    (𝔼 x, flag (∃ s : Signs, strip (center m s) x x)) ≤ 1/2^2668 := by
  refine (Four.sum_bound (fun s x => strip (center m s) x x) (fun _ => diagonal _)).trans ?_
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Fintype.card_fin,
    show switched stock = 394 by rfl]
  norm_num
end Circuit.Rectangle
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
