import FormalProof4FHE.LWE.GSWOneCircularTangentThin

/-! # Extrapolation over the sets where guesses are made -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Grid
open Recycle Restriction Prediction GSWSelfKey Interaction Extrapolate

variable {q n : ℕ} [NeZero q] (χ : ProbComp (ZMod q)) (a : ℕ)
  (K : BatchTranscript (ZMod q) n (n.choose 2) → ProbComp Bool) (d r : ℕ)
local notation "N" => n.choose 2
local notation "F" => thin (Clique.response χ a K)

def trial (i : ℕ) : Prefix.Test q d N :=
  if i = r then fun _ ↦ pure false
  else if hj : node d r i ≤ n then uniformTest (single a K d) _ hj
  else fun _ ↦ pure false

def test := sample r (trial a K d r) (fun _ ↦ pure false)

theorem terms (hn : d*r^2 ≤ n) (i : ℕ) (hi : i ≤ 2*r) :
    let L := LearningWithErrors.distr (binary d N χ)
    let U := LearningWithErrors.uniformDistr (binary d N χ)
    delta L U (trial a K d r i) - delta L U (fun _ ↦ pure false) =
      if i = r then 0 else mean F (node d r i) := by
  dsimp only
  by_cases he : i = r
  · simp [trial, he]
  obtain ⟨hl, hh⟩ := node_range (d := d) hi he
  rw [trial, ite_eq_right he, dite_eq_left (hh.trans hn), ite_eq_right he, uniformTest_eq]
  unfold mean
  congr 1
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  dsimp only
  rw [single_eq χ a K _ (hl.trans (Finset.mem_powersetCard.mp hS).2.ge)]
  simp [delta, score]

theorem origin : mean F 0 = value a χ K 0 := by
  simp [mean, layer, thin, Clique.small χ a K ∅ (by simp)]

noncomputable def residual := (-1 : ℝ)^r * difference d r (mean (high r F))

theorem comparison (hn : d*r^2 ≤ n) :
    |value a χ K 0 - residual χ a K d r| =
      (2 * ((2*r+1 : ℕ) : ℝ)) * LearningWithErrors.realAdvantage (binary d N χ)
        (test a K d r) := by
  have he := weighted_identity d r (mean F) _ _ _ _ (terms χ a K d r hn)
  rw [origin, cancel _ r d hn] at he
  have h : (-1 : ℝ)^r * (-1)^r = 1 := by rw [← mul_pow]; simp
  rw [residual, he, mul_add, ← mul_assoc, h, one_mul, sub_add_cancel_left,
    abs_neg, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * ((2*r+1 : ℕ) : ℝ)),
    advantage_eq_boolDistAdvantage]
  rfl

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Grid
