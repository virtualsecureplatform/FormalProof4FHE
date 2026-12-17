import FormalProof4FHE.LWE.GSWOneCircularDirectBatch

/-! # Exact grid comparison without a compiler or a separate zero test -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct
open GSWSampling Interaction Extrapolate

variable {q n d : ℕ} [NeZero q] (h : d ≤ n) (r : ℕ) (g : GSWGadget.Parameters q)
  (p : ℕ) (χ : ProbComp (ZMod q)) (D : Observer g n p)
local notation "M" => errorCount g n p
local notation "F" => Grid.thin (curve g p χ D)
local notation "B" => base h g p D

def trial (i : ℕ) : Prefix.Test q d M :=
  if i = r then B
  else if hj : node d r i ≤ n then uniformTest (single h g p D) _ hj
  else B

def test := sample r (trial h r g p D) B

theorem terms (hn : d*r^2 ≤ n) (i : ℕ) (hi : i ≤ 2*r) :
    let L := LearningWithErrors.distr (binary d M χ)
    let U := LearningWithErrors.uniformDistr (binary d M χ)
    delta L U (trial h r g p D i) - delta L U B =
      if i = r then 0 else mean F (node d r i) := by
  dsimp only
  by_cases he : i = r
  · simp [trial, he]
  obtain ⟨hl, hh⟩ := node_range (d := d) hi he
  rw [trial, ite_eq_right he, dite_eq_left (hh.trans hn), ite_eq_right he, uniformTest_eq]
  unfold mean
  congr 1
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  exact single_eq h g p χ D S (hl.trans (Finset.mem_powersetCard.mp hS).2.ge)

theorem comparison (hn : d*r^2 ≤ n) :
    |curve g p χ D ∅ - Grid.transform (curve g p χ D) d r| =
      (2 * ((2*r+1 : ℕ) : ℝ)) * LearningWithErrors.realAdvantage (binary d M χ)
        (test h r g p D) := by
  have he := weighted_identity d r (mean F) _ _ _ _ (terms h r g p χ D hn)
  have hm : mean F 0 = curve g p χ D ∅ := by simp [mean, layer, Grid.thin]
  rw [hm, cancel _ r d hn] at he
  have hu : (-1 : ℝ)^r * (-1)^r = 1 := by rw [← mul_pow]; simp
  rw [Grid.transform, he, mul_add, ← mul_assoc, hu, one_mul, sub_add_cancel_left,
    abs_neg, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * ((2*r+1 : ℕ) : ℝ)),
    advantage_eq_boolDistAdvantage]
  rfl

theorem finite_bound (hn : 2*(d*r^2) ≤ n) (H : ℝ)
    (hp : ∀ m ≤ n/2+1, |Grid.prefixSum (curve g p χ D) r m| ≤ H) :
    advantage g n p χ D ≤
      (2 * ((2*r+1 : ℕ) : ℝ)) * LearningWithErrors.realAdvantage (binary d M χ)
        (test h r g p D) + ((2*r+1 : ℕ) : ℝ) * (H * (1/2 : ℝ)^(r/3)) := by
  rw [← origin, ← comparison h r g p χ D (by omega)]
  let x := curve g p χ D ∅
  let y := Grid.transform (curve g p χ D) d r
  have ht : |x| ≤ |x-y| + |y| := by simpa using abs_add_le (x-y) y
  refine ht.trans (add_le_add le_rfl ?_)
  unfold y
  rw [Grid.transform, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact Grid.prefix_bound _ hn H hp

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct
