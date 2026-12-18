module

public import FormalProof4FHE.TFHE.PBSMaskTape

@[expose] public section

/-! The mask estimate is for the signed output path actually used by
the lookup. Only the 630 body remainders receive an absolute worst-case
bound. No distribution is imposed on any accumulated projection. -/

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive

open Words Words.Fourier Words.Fourier.Stockham Projected
open scoped BigOperators

noncomputable section

namespace Trial

variable (p : Trial)

def trace (R : RingTape) :=
  path (backend p.t) (bounded p.t) p.center p.lut (withRing p.s R) p.x

def pos (i : RoundIdx) := p.addr.target (i.val+1)

/-- Reindex the 1024 non-body terms from secret order to mask order. -/
def weights (i : RoundIdx) : Poly := fun j =>
  signs p.s.highKey (p.addr.key i) (p.pos i) ((order (p.pos i)).symm j).succ

theorem weights_le (i : RoundIdx) (j : Index) : |p.weights i j| ≤ 1 :=
  signs_le _ p.s.highSmall _ _ _

theorem mask_term (R : RingTape) (i : RoundIdx) (j : Index) :
    (p.trace R).term (i,j.succ) =
      ((p.weights i (order (p.pos i) j):ℝ) *
        roundingError (difference p.addr i (p.state R i.val) false (order (p.pos i) j)) 14
          / 262144) / 16384 := by
  rw [RotationData.term, weights, Equiv.symm_apply_apply,
    show 32 - stock.levels * stock.bgBits = 14 by decide +kernel]
  have he : (p.trace R).coeff i j.succ =
      difference p.addr i (p.state R i.val) false (order (p.pos i) j) := by
    change gathered (difference p.addr i (p.state R i.val)) (p.pos i) j.succ = _
    rw [gathered, Fin.cases_succ]
    rfl
  have hw : (p.trace R).weight i j.succ = signs p.s.highKey (p.addr.key i) (p.pos i) j.succ :=
    rfl
  rw [he, hw, div_div]
  norm_num

theorem sum_mask (R : RingTape) (i : RoundIdx) :
    (∑ j : Index, (p.trace R).term (i,j.succ)) =
      p.valueAt p.weights i (p.state R i.val) / 16384 := by
  rw [valueAt, score, Finset.sum_div]
  exact Fintype.sum_equiv (order (p.pos i)) _ _ (p.mask_term R i)

theorem sum_all (R : RingTape) :
    (∑ i, ∑ j, (p.trace R).term (i,j)) =
      (∑ i, (p.trace R).term (i,0)) + p.actual p.weights R / 16384 := by
  simp only [Fin.sum_univ_succ (n := 1024), sum_mask, Finset.sum_add_distrib,
    ← Finset.sum_div, actual]

theorem body_bound (R : RingTape) :
    |∑ i, (p.trace R).term (i,0)| ≤ 630 * (8192 / 2^32) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun i _ => (p.trace R).term_le (i,0))).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num [stock,tfhepp,halfStep]

theorem projection_tail :
    (𝔼 R, flag (1/10 ≤ |∑ i, ∑ j, (p.trace R).term (i,j)|)) ≤ 1/2^42 := by
  refine le_trans ?_ (p.two_sides _ p.weights_le)
  apply Finset.expect_le_expect
  intro R _
  rw [sum_all]
  by_cases h : 1610 ≤ |p.actual p.weights R|
  · rw [flag_true h]
    unfold flag
    split <;> norm_num
  have ht := abs_add_le (∑ i, (p.trace R).term (i,0)) (p.actual p.weights R / 16384)
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 16384)] at ht
  rw [flag_false h]
  exact (flag_false (by linarith [p.body_bound R])).le

end Trial

/-- Stock 3×6 digit rounding, including the effect of the certified
finite FFT. The bound is uniform over all error words. -/
theorem projection_tail (t : Twiddles) (s : Setup stock) (center : ℤ)
    (x : Errors stock) (lut : LUT) :
    (𝔼 R, flag (1/10 ≤ |∑ i, ∑ j, (path (backend t) (bounded t) center lut
      (withRing s R) x).term (i,j)|)) ≤ 1/2^42 :=
  (Trial.mk t s center x lut).projection_tail

end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive
