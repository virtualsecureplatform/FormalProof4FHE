import FormalProof4FHE.LWE.GSWOneCircularCornerPower

/-! # Exact independent-set count for the complete list and a full-key bound -/

open OracleComp
open scoped FormalProof4FHE BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Corner
open GSWSampling Interaction Orbit Restriction

variable {q d n l : ℕ} [NeZero q] (I : List (Triangle.Index d))

def small (d : ℕ) : Finset (Groups d) := insert ∅ (layer d 1)

theorem small_card : (small d).card = d+1 := by
  rw [small, Finset.card_insert_of_notMem (by simp [layer]), count, Nat.choose_one_right]

theorem small_iff (S : Groups d) : S ∈ small d ↔ S.card ≤ 1 := by
  simp only [small, Finset.mem_insert, layer, Finset.mem_powersetCard,
    Finset.subset_univ, true_and, ← Finset.card_eq_zero]
  omega

theorem small_free (S : Groups d) (hs : S ∈ small d) : Free I S := by
  intro u _
  obtain ⟨i,j,hij,rfl⟩ := Triangle.covers u
  rw [Half.pair_rank]
  exact or_iff_not_imp_left.mpr fun h hj ↦
    hij.ne (Finset.card_le_one.mp ((small_iff S).mp hs) _ (not_not.mp h) _ hj)

theorem complete_free (hall : ∀ u, u ∈ I) (S : Groups d) : Free I S ↔ S ∈ small d := by
  refine ⟨fun hf ↦ (small_iff S).mpr (Finset.card_le_one.mpr ?_), small_free I S⟩
  intro i hi j hj
  have he (x y : Fin d) (hx : x ∈ S) (hy : y ∈ S) (h : x < y) : False := by
    have ha := hf (Triangle.rank x y h) (hall _)
    rw [Half.pair_rank] at ha
    exact ha.elim (· hx) (· hy)
  exact le_antisymm (le_of_not_gt (he j i hj hi)) (le_of_not_gt (he i j hi hj))

variable (e : Fin d ⊕ Fin l ≃ Fin n) (g : GSWGadget.Parameters q) (p : ℕ)
  (χ : ProbComp (ZMod q)) (D : Observer g n p)
local notation "M" => errorCount g n p

theorem clean (hall : ∀ u, u ∈ I) :
    evalDist (perturbed (keep q I) e g p χ D) = evalDist (real g n p χ >>= D) := by
  rw [← full e g p χ D]
  have hz (s : Prediction.Bits d) (w : Tape d) :
      deviation (keep q I) s w = 0 := by funext u; simp [deviation, keep, hall]
  simp only [perturbed, hz, spread_zero, add_zero, game]
  refine evalDist_bind_congr' _ fun _ ↦ ?_
  exact SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero _ (by simp) _

theorem complete_bound (hall : ∀ u, u ∈ I) :
    ((d:ℝ)+1) * ((real g n p χ >>= D).boolDistAdvantage (ideal g n p >>= D))^2 ≤
      4 * 2^d * LearningWithErrors.realAdvantage (binary d (M+M) χ) (graphTest I e g p D) := by
  have he := count_bound I e g p χ D (small d) (small_free I)
  unfold ProbComp.boolDistAdvantage at he ⊢
  rw [small_card, Nat.cast_add, Nat.cast_one, probOutput_congr rfl (clean I e g p χ D hall)] at he
  exact he

theorem circular_bound (hall : ∀ u, u ∈ I) :
    advantage g n p χ D ≤
      Real.sqrt (4 * 2^d * LearningWithErrors.realAdvantage
        (binary d (M+M) χ) (graphTest I e g p D) / ((d:ℝ)+1)) +
      LearningWithErrors.realAdvantage (binary n M χ) (liftObserver g n p D) := by
  refine (advantage_le g n p χ D).trans (add_le_add ?_ le_rfl)
  refine Real.le_sqrt_of_sq_le ((le_div_iff₀ (by positivity : 0 < (d:ℝ)+1)).mpr ?_)
  rw [mul_comm]
  exact complete_bound I e g p χ D hall

end FormalProof4FHE.LWE.GSWOneCircular.Corner
