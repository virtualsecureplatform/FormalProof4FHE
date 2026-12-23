import FormalProof4FHE.LWE.GSWOneCircularSearchFiberFamily

/-! # The total squared mass of all conditional groups -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.SearchFiber
open Prediction BoundedMoment SearchSpectrum

variable {h : ℕ}

theorem orthogonal (w y : Bits h) :
    (∑ z, (Parity.walsh z w : ℝ) * Parity.walsh z y) =
      if w = y then (Fintype.card (Bits h) : ℝ) else 0 := by
  have hm (z : Bits h) : Parity.walsh z w * Parity.walsh z y =
      Parity.walsh z (Parity.combine w y) := by
    unfold Parity.walsh
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    unfold Parity.combine
    cases z i <;> cases w i <;> cases y i <;> rfl
  have he : Parity.combine w y = Parity.emptyBits ↔ w = y := by
    constructor
    · intro hw
      funext i
      simpa [Parity.combine, Parity.emptyBits] using congrFun hw i
    · rintro rfl
      funext i
      simp [Parity.combine, Parity.emptyBits]
  simp only [← Int.cast_mul, hm, Parity.orthogonal, he]

theorem parseval (f : Bits h → ℝ) :
    (∑ u, ((∑ w, (Parity.walsh u w : ℝ) * f w) / (Fintype.card (Bits h) : ℝ))^2) =
      (∑ w, (f w)^2) / (Fintype.card (Bits h) : ℝ) := by
  have inner (w : Bits h) :
      (∑ u, (Parity.walsh u w : ℝ) * f w * (∑ y, (Parity.walsh u y : ℝ) * f y)) =
        (Fintype.card (Bits h) : ℝ) * (f w)^2 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_mul_mul_comm (↑(Parity.walsh _ w) : ℝ) (f w) _ _, ← Finset.sum_mul,
      orthogonal, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, sq]
  simp only [div_pow, ← Finset.sum_div]
  conv_lhs =>
    arg 1
    enter [2,u]
    rw [sq, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [inner, ← Finset.mul_sum]
  rw [sq, mul_div_mul_left _ _ (by positivity)]

variable {q l d : ℕ} [NeZero q] (e : Fin h ⊕ Fin l ≃ Fin d)
  (a : ℕ) (χ : ProbComp (ZMod q))
  (S : BatchTranscript (ZMod q) d (d.choose 2) → ProbComp (Bits d))
local notation "N" => d.choose 2
local notation "Draw" => Bits d × BatchTranscript (ZMod q) d (d.choose 2)

noncomputable def energy (x : Draw) := ∑ u, (group e a S x u)^2

omit [NeZero q] in
theorem energy_le (x : Draw) :
    energy e a S x ≤ (Pr[= x.1 | guess e a S (PartialSearch.known e x.1) x.2]).toReal := by
  unfold energy guess
  simp only [restrict]
  rw [parseval (fun w ↦ response a S x (Parity.extendMask e w)),
    BlockBinary.probOutput_bind_uniform_fintype_toReal]
  conv_rhs => rw [← Equiv.sum_comp (Parity.flipBy ((Restriction.join e Bool).symm x.1).1)]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ ↦ ?_) (by positivity)
  simp only [response, combine_eq]
  rw [sq]
  apply mul_le_of_le_one_right ENNReal.toReal_nonneg
  rw [← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one

theorem mean_energy_le :
    expectation (Pair.instanceDraw d N χ) (energy e a S) ≤ RandomCheck.score (solve e a S) χ :=
  (Span.mono_E _ (energy_le e a S)).trans (PartialSearch.project_le e χ (guess e a S))

open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
theorem energy_negligible {d h l : ℕ → ℕ}
    (E : ∀ k, Fin (h k) ⊕ Fin (l k) ≃ Fin (d k))
    (F : ∀ k, Input k (d k) → ProbComp (Bits (d k)))
    (hb : negligible (fun k ↦ ENNReal.ofReal (SearchFiber.cost E F k))) :
    negligible (fun k ↦ ENNReal.ofReal
      (expectation (Pair.instanceDraw (d k) ((d k).choose 2) (narrow k))
        (energy (E k) (cutoff k) (F k)))) := by
  refine negligible_of_le ?_ (solve_negligible E F hb)
  intro k
  exact ENNReal.ofReal_le_ofReal (mean_energy_le _ _ _ _)

end FormalProof4FHE.LWE.GSWOneCircular.SearchFiber
