import FormalProof4FHE.LWE.GSWOneCircularWalsh

/-! # The full stored-key gap as a sum of signed binary LWE tests -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Parity
open Prediction GSWSampling GSWStoredSecurityView

variable {q n d : ℕ} [NeZero q] (e : Fin d ⊕ Fin d ≃ Fin n)
  (χ : ProbComp (ZMod q)) (g : GSWGadget.Parameters q) (p : ℕ) (D : Observer g n p)
local notation "M" => errorCount g n p

def masked (w : Bits n) := Pair.instanceDraw n M χ >>= fun x ↦
  D (view g p x (combine x.1 w))

def base := Pair.instanceDraw n M χ >>= fun x ↦ D (storeTranscript g x.2)

noncomputable def gap (w : Bits n) :=
  (Pr[= true | masked χ g p D w]).toReal - (Pr[= true | base χ g p D]).toReal

theorem circular_gap : advantage g n p χ D = |gap χ g p D emptyBits| := by
  have hr : evalDist (masked χ g p D emptyBits) = evalDist (real g n p χ >>= D) := by
    refine Eq.trans ?_ (initial g p χ D)
    unfold Prediction.sequence stage masked
    refine evalDist_bind_congr' _ fun x ↦ ?_
    have hx (r : Bits n) : mix 0 x.1 r = combine x.1 emptyBits := by
      funext i; simp [mix, combine, emptyBits]
    simp only [hx]
    exact (SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero _ (by simp) _).symm
  have hb : evalDist (base χ g p D) = evalDist (zero g n p χ >>= D) := by
    simp only [base, Pair.instanceDraw, zero, LearningWithErrors.distr, binary,
      embeddedBatchProblem, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
    exact (evalDist_bind_bind_swap _ _ _).symm
  unfold advantage ProbComp.boolDistAdvantage gap
  rw [probOutput_congr rfl hr, probOutput_congr rfl hb]

variable (z : Bits n)

noncomputable def coefficient :=
  (∑ w, (walsh z w : ℝ) * gap χ g p D w) / (Fintype.card (Bits n) : ℝ)

theorem inversion : advantage g n p χ D = |∑ a, coefficient χ g p D a| := by
  rw [circular_gap]
  unfold coefficient
  rw [← Finset.sum_div, Finset.sum_comm]
  simp only [← Finset.sum_mul, orthogonal, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [mul_div_cancel_left₀ _ (by positivity)]

def chosen (t : ℤ) (b : Bits d) (r : Bits n) :=
  if score e z b r = t then stamp g p r else 0

def branch (t : ℤ) (w : Bits n) :=
  if walsh z w = t then masked χ g p D w else base χ g p D

def side (t : ℤ) := game e (first e z) (second e z) χ g p D (chosen e g p z t)

theorem branch_law (t : ℤ) :
    evalDist (side e χ g p D z t) = evalDist (($ᵗ Bits n) >>= branch χ g p D z t) := by
  unfold side game shifted
  let F := fun (x : Bits n × BatchTranscript (ZMod q) n M) (w : Bits n) ↦
    D (storeTranscript g (x.2 + chosen e g p z t
      (sketch e (first e z) (second e z) x.1) (combine x.1 w)))
  trans evalDist (Pair.instanceDraw n M χ >>= fun x ↦ ($ᵗ Bits n) >>= F x)
  · refine evalDist_bind_congr' _ fun x ↦ ?_
    exact (evalDist_bind_bijective_uniform_cross (flipBy x.1) (flipBy x.1).bijective
      (fun r ↦ D (storeTranscript g (x.2 + chosen e g p z t
        (sketch e (first e z) (second e z) x.1) r)))).symm
  rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun w ↦ ?_
  by_cases h : walsh z w = t <;> simp [chosen, score_eq, branch, h, masked, view, base]

theorem signed :
    (Pr[= true | side e χ g p D z 1]).toReal -
      (Pr[= true | side e χ g p D z (-1)]).toReal = coefficient χ g p D z := by
  rw [probOutput_congr rfl (branch_law e χ g p D z 1),
    probOutput_congr rfl (branch_law e χ g p D z (-1)),
    BlockBinary.probOutput_bind_uniform_fintype_toReal,
    BlockBinary.probOutput_bind_uniform_fintype_toReal, ← sub_div, ← Finset.sum_sub_distrib]
  unfold coefficient
  congr 1
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rcases unit z w with h|h <;> simp [branch, h, gap]

def walshTest := reduction e (first e z) (second e z) g p D
  (chosen e g p z 1) (chosen e g p z (-1))

theorem coefficient_cost : |coefficient χ g p D z| =
    2 * LearningWithErrors.realAdvantage (binary d M χ) (walshTest e g p D z) := by
  rw [← signed e χ g p D z]
  exact exact_cost e (first e z) (second e z) χ g p D _ _

end FormalProof4FHE.LWE.GSWOneCircular.Parity
