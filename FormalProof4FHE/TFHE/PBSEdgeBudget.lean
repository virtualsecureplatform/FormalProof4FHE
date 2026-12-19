module
public import FormalProof4FHE.TFHE.PBSEdgeSecond
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Edge
open Triple.Dormant Double Fiber
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool)

theorem price (d g : ℕ) :
    Merge.increase rows t b d (g+1) ≤
      g * (8357:ℝ) + Coincide.later rows t b d g := by
  rw [Coincide.omit_first]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (first_gain rows t b d) (by positivity)) _

theorem chain42 (g : ℕ)
    (h : Coincide.later rows t b 42 g ≤ 266287969565 + (g:ℝ) * 266287961208) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 42 (chain (g+2)))) ≤
      (g+2:ℕ)*(1/2^40) := by
  apply Merge.chain42
  rw [Nat.cast_succ]
  refine (price rows t b 42 g).trans ?_
  linarith only [h]

theorem chain44 (g : ℕ)
    (h : Coincide.later rows t b 44 g ≤ 8588883229 + (g:ℝ) * 8588874872) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 44 (chain (g+2)))) ≤
      (g+2:ℕ)*(1/2^40) := by
  apply Merge.chain44
  rw [Nat.cast_succ]
  refine (price rows t b 44 g).trans ?_
  linarith only [h]

theorem chain46 (g : ℕ)
    (h : Coincide.later rows t b 46 g ≤ 8385821 + (g:ℝ) * 8377464) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 46 (chain (g+2)))) ≤
      (g+2:ℕ)*(1/2^40) := by
  apply Merge.chain46
  rw [Nat.cast_succ]
  refine (price rows t b 46 g).trans ?_
  linarith only [h]

theorem chain48 (g : ℕ)
    (h : Coincide.later rows t b 48 g ≤ 29981 + (g:ℝ) * 21624) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 48 (chain (g+2)))) ≤
      (g+2:ℕ)*(1/2^40) := by
  apply Merge.chain48
  rw [Nat.cast_succ]
  refine (price rows t b 48 g).trans ?_
  linarith only [h]

theorem three48 :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 48 (chain 3))) ≤
      (3:ℝ)*(1/2^40) := by
  simpa only [show (1:ℕ)+2 = 3 by rfl,Nat.cast_ofNat] using chain48 rows t b 1 (by norm_num [Coincide.later])
end Circuit.Edge
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
