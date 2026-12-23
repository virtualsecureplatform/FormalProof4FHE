import FormalProof4FHE.LWE.GSWOneCircularWeighted

/-! # Isolating the high order difference with one binary LWE challenge -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Extrapolate
open GSWSampling Prefix Prediction

noncomputable def difference (d r : ℕ) (f : ℕ → ℝ) :=
  (∑ i ∈ Finset.range (2*r+1), weight r i * f (node d r i)) / (Nat.centralBinom r : ℝ)

theorem approximation (d r : ℕ) (f : ℕ → ℝ) (P : Polynomial ℝ) (hp : P.natDegree < r)
    (ε : ℝ) (he : ∀ i ≤ 2*r, |f (node d r i) - P.eval (node d r i : ℝ)| ≤ ε) :
    |difference d r f| ≤ ((2*r+1 : ℕ) : ℝ) * ε := by
  have hp0 : 0 < (Nat.centralBinom r : ℝ) := by exact_mod_cast Nat.centralBinom_pos r
  unfold difference
  rw [abs_div, abs_of_pos hp0, div_le_iff₀ hp0]
  rw [← sub_zero (∑ i ∈ Finset.range (2*r+1), weight r i * f (node d r i)),
    ← annihilate d P hp, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ _ ∈ Finset.range (2*r+1), ε * (Nat.centralBinom r : ℝ))
    (Finset.sum_le_sum fun i hi ↦ ?_) (by rw [Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_assoc])
  rw [← mul_sub, abs_mul, mul_comm, weight_abs]
  have h := he i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  exact mul_le_mul h (by exact_mod_cast Nat.choose_le_centralBinom i r)
    (by positivity) ((abs_nonneg _).trans h)

variable {q n d : ℕ} [NeZero q] (h : d ≤ n) (r : ℕ)
  (χ : ProbComp (ZMod q)) (g : GSWGadget.Parameters q) (p : ℕ) (D : Observer g n p)
local notation "M" => errorCount g n p

noncomputable def response (j : ℕ) :=
  (Pr[= true | sequence g p χ D j]).toReal - (Pr[= true | zero g n p χ >>= D]).toReal

def base := pad h (fun _ ↦ liftObserver g n p D)

def term (i : ℕ) : Test q d M :=
  if i = r then base h g p D else pad h (control g p D (node d r i))

def reduction := sample r (term h r g p D) (base h g p D)

theorem term_eq (i : ℕ) (hi : i ≤ 2*r) :
    let S := LearningWithErrors.distr (binary d M χ)
    let U := LearningWithErrors.uniformDistr (binary d M χ)
    delta S U (term h r g p D i) - delta S U (base h g p D) =
      if i = r then 0 else response χ g p D (node d r i) := by
  dsimp only
  by_cases he : i = r
  · simp [term, he]
  rw [term, ite_eq_right he, ite_eq_right he]
  unfold delta score base
  have hl := later h χ g p D _ (node_range (d := d) hi he).1
  have hu := common h χ g p D (node d r i)
  have hb := plain h χ g p D
  unfold LearningWithErrors.realExperiment at hl hb
  unfold LearningWithErrors.randomExperiment at hu
  rw [probOutput_congr rfl hl, probOutput_congr rfl hb, probOutput_congr rfl hu]
  unfold response
  ring

theorem weighted_identity {α : Type} (d r : ℕ) (F : ℕ → ℝ) (S U : ProbComp α)
    (T : ℕ → α → ProbComp Bool) (B : α → ProbComp Bool)
    (terms : ∀ i ≤ 2*r, delta S U (T i) - delta S U B =
      if i = r then 0 else F (node d r i)) :
    difference d r F = (-1 : ℝ)^r * F 0 +
      (2 * ((2*r+1 : ℕ) : ℝ)) * delta S U (sample r T B) := by
  let G := fun i ↦ weight r i * F (node d r i)
  have hs : (∑ i ∈ Finset.range (2*r+1), weight r i *
      (delta S U (T i) - delta S U B)) =
      (∑ i ∈ Finset.range (2*r+1), G i) - G r := by
    have hr : r ∈ Finset.range (2*r+1) := Finset.mem_range.mpr (by omega)
    rw [← Finset.sum_erase_eq_sub hr]
    rw [← Finset.sum_erase_add _ _ hr]
    rw [terms r (by omega), ite_eq_left rfl, mul_zero, add_zero]
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hi
    rw [terms i (Nat.le_of_lt_succ (Finset.mem_range.mp hm)), ite_eq_right hne]
  have hc : G r = (-1 : ℝ)^r * (Nat.centralBinom r : ℝ) * F 0 := by
    simp [G, node_center, weight, Nat.centralBinom, show 2*r-r=r by omega]
  rw [delta_sample, hs, hc]
  change (∑ i ∈ Finset.range (2*r+1), G i) / (Nat.centralBinom r : ℝ) = _
  have hn : (Nat.centralBinom r : ℝ) ≠ 0 := by exact_mod_cast Nat.centralBinom_ne_zero r
  field_simp
  ring

theorem identity :
    let F := response χ g p D
    let S := LearningWithErrors.distr (binary d M χ)
    let U := LearningWithErrors.uniformDistr (binary d M χ)
    difference d r F = (-1 : ℝ)^r * F 0 +
      (2 * ((2*r+1 : ℕ) : ℝ)) * delta S U (reduction h r g p D) := by
  exact weighted_identity d r _ _ _ (term h r g p D) (base h g p D) (term_eq h r χ g p D)

theorem bound :
    advantage g n p χ D ≤ |difference d r (response χ g p D)| +
      (2 * ((2*r+1 : ℕ) : ℝ)) *
        LearningWithErrors.realAdvantage (binary d M χ) (reduction h r g p D) := by
  have ha : advantage g n p χ D = |(-1 : ℝ)^r * response χ g p D 0| := by
    unfold advantage ProbComp.boolDistAdvantage response
    rw [probOutput_congr rfl (initial g p χ D), abs_mul, abs_pow]
    simp
  rw [ha, advantage_eq_boolDistAdvantage]
  have he := identity h r χ g p D
  dsimp only at he
  rw [eq_sub_of_add_eq he.symm]
  refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * ((2*r+1 : ℕ) : ℝ))]
  exact le_rfl

end FormalProof4FHE.LWE.GSWOneCircular.Extrapolate
