import FormalProof4FHE.LWE.GSWOneCircularSubset
import FormalProof4FHE.LWE.GSWOneCircularUnrank

/-! # Sampling replacement sets for the signed LWE test -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Interaction
open GSWSampling Extrapolate

variable {n : ℕ}

def uniformTest {α : Type} (T : Groups n → α → ProbComp Bool)
    (j : ℕ) (hj : j ≤ n) : α → ProbComp Bool :=
  fun x ↦ Unrank.sampler n j hj >>= fun S ↦ T S.val x

theorem uniformTest_eq {α : Type} (T : Groups n → α → ProbComp Bool)
    (j : ℕ) (hj : j ≤ n) (L U : ProbComp α) (B : α → ProbComp Bool) :
    delta L U (uniformTest T j hj) - delta L U B =
      mean (fun S ↦ delta L U (T S) - delta L U B) j := by
  let _ : NeZero (n.choose j) := ⟨(Nat.choose_pos hj).ne'⟩
  have hn : (n.choose j : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj).ne'
  have hs := (Equiv.ofBijective _ (Unrank.bijective n j)).sum_comp (fun S ↦ delta L U (T S.val))
  change (∑ i : Fin (n.choose j), delta L U (T (Unrank.decode n j i).val)) = _ at hs
  have he : uniformTest T j hj =
      Binomial.sampleAt n j hj (fun k ↦ T (Unrank.decode n j k).val) :=
    funext (Unrank.sampler_bind n j hj T)
  rw [he, Binomial.sampleAt_eq, delta_draw, mean, Finset.sum_sub_distrib, Finset.sum_const,
    count, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hn, hs]
  congr 2
  exact Finset.sum_attach (layer n j) (fun S ↦ delta L U (T S))

variable {q d : ℕ} [NeZero q] (h : d ≤ n) (r : ℕ)
  (χ : ProbComp (ZMod q)) (g : GSWGadget.Parameters q) (p : ℕ) (D : Observer g n p)
local notation "M" => errorCount g n p

def trial (i : ℕ) : Prefix.Test q d M :=
  if i = r then base h g p D
  else if hj : node d r i ≤ n then uniformTest (single h g p D) _ hj
  else base h g p D

def reduction := sample r (trial h r g p D) (base h g p D)

theorem term_law (hn : d*r^2 ≤ n) (i : ℕ) (hi : i ≤ 2*r) :
    let L := LearningWithErrors.distr (binary d M χ)
    let U := LearningWithErrors.uniformDistr (binary d M χ)
    delta L U (trial h r g p D i) - delta L U (base h g p D) =
      if i = r then 0 else mean (gap χ g p D) (node d r i) := by
  dsimp only
  by_cases he : i = r
  · simp [trial, he]
  obtain ⟨hl, hh⟩ := node_range (d := d) hi he
  rw [trial, ite_eq_right he, dite_eq_left (hh.trans hn), ite_eq_right he, uniformTest_eq]
  unfold mean
  congr 1
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  exact single_eq h χ g p D S (hl.trans (Finset.mem_powersetCard.mp hS).2.ge)

theorem bound (hn : d*r^2 ≤ n) :
    advantage g n p χ D ≤
      |difference d r (mean (high r (gap χ g p D)))| + (2 * ((2*r+1 : ℕ) : ℝ)) *
        LearningWithErrors.realAdvantage (binary d M χ) (reduction h r g p D) := by
  have he := weighted_identity d r (mean (gap χ g p D)) _ _ _ _ (term_law h r χ g p D hn)
  have ha : advantage g n p χ D = |(-1 : ℝ)^r * mean (gap χ g p D) 0| := by
    rw [abs_mul, abs_pow, initial_gap]
    simp
  rw [ha, advantage_eq_boolDistAdvantage, ← cancel _ r d hn, eq_sub_of_add_eq he.symm]
  refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * ((2*r+1 : ℕ) : ℝ))]
  exact le_rfl

end FormalProof4FHE.LWE.GSWOneCircular.Interaction
