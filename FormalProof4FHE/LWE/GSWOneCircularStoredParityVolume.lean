import FormalProof4FHE.LWE.GSWOneCircularStoredParityValidate

/-! # Uniform false acceptance with an adaptive candidate from the same transcript -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity
open GSWSelfKey Prediction BoundedMoment GSWStoredSecurityView GSWSampling GSWMixedStoredView

variable {q n : ℕ} [NeZero q] (χ : ProbComp (ZMod q))
  (g : GSWGadget.Parameters q) (p : ℕ) (E : ℕ) (S : StoredView g n p → ProbComp (Bits n))
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n (errorCount g n p)
local notation "Mat" => Matrix (Fin n) (Fin (errorCount g n p)) (ZMod q)
local notation "Vec" => Fin (errorCount g n p) → ZMod q
local notation "Key" => keygen (n := n) (p := p) g χ

theorem point (X : Raw) :
    (Pr[= true | validate g p E S (storeTranscript g X)]).toReal ≤
      ∑ s : Bits n, if check g p E X s = true then (1:ℝ) else 0 := by
  rw [← RandomCheck.indicator, validate, expectation_map, readView_storeTranscript]
  unfold expectation
  refine Finset.sum_le_sum fun s _ ↦ ?_
  by_cases h : check g p E X s = true
  · simp only [h, ite_true, mul_one]
    rw [ ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one
  · simp [h]

theorem window (A : Mat) (s : Bits n) :
    (∑ b : Vec, if check g p E (A,b) s = true then (1:ℝ) else 0) ≤ (2*(E:ℝ)+1)^M := by
  have h := volume g p E A s
  rw [Fintype.card_subtype] at h
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast h

theorem false_positive :
    (Pr[= true | ideal g n p >>= validate g p E S]).toReal ≤
      2^n * (2*(E:ℝ)+1)^M / (q:ℝ)^M := by
  have he : evalDist (ideal g n p >>= validate g p E S) =
      evalDist (do
        let A ← $ᵗ Mat
        let b ← $ᵗ (Vec)
        validate g p E S (storeTranscript g (A,b))) := by
    simp only [ideal, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
    rw [evalDist_bind, ← FiniteProduct.evalDist_independent_uniform_product, ← evalDist_bind]
    simp only [bind_assoc, pure_bind]
  rw [probOutput_congr rfl he, average]
  refine Finset.expect_le Finset.univ_nonempty fun A _ ↦ ?_
  rw [BlockBinary.probOutput_bind_uniform_fintype_toReal]
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (Finset.sum_le_sum fun b _ ↦ point g p E S (A,b)).trans ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun s _ ↦ window g p E A s).trans ?_
  simp [Bits]

theorem validation_bound (hχ : ∀ x ∈ support χ, (LatticeCrypto.centeredRepr x).natAbs ≤ E) :
    success χ g p S ≤ advantage g n p χ (validate g p E S) +
      LearningWithErrors.realAdvantage (binary n M χ) (liftObserver g n p (validate g p E S)) +
      2^n * (2*(E:ℝ)+1)^M / (q:ℝ)^M := by
  rw [← zero_advantage]
  refine (real_le χ g p E S hχ).trans ?_
  refine le_trans ?_ (add_le_add (ProbComp.boolDistAdvantage_triangle
    (real g n p χ >>= validate g p E S) (zero g n p χ >>= validate g p E S)
      (ideal g n p >>= validate g p E S)) (false_positive g p E S))
  unfold ProbComp.boolDistAdvantage
  exact sub_le_iff_le_add.mp (le_abs_self _)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity
