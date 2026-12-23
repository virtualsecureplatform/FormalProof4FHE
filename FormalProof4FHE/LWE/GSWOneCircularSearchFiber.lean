import FormalProof4FHE.LWE.GSWOneCircularPartialSearch

/-! # Grouping conditional recovery coefficients by their hidden coordinates -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.SearchFiber
open Prediction Restriction BoundedMoment SearchSpectrum

variable {q h l d : ℕ} [NeZero q] (e : Fin h ⊕ Fin l ≃ Fin d)
  (a : ℕ) (χ : ProbComp (ZMod q))
  (S : BatchTranscript (ZMod q) d (d.choose 2) → ProbComp (Bits d))
local notation "N" => d.choose 2
local notation "Raw" => BatchTranscript (ZMod q) d (d.choose 2)
local notation "Draw" => Bits d × Raw

def guess (b : Bits l) (X : Raw) :=
  ($ᵗ Bits h) >>= fun g ↦ S (SearchSpectrum.insert a (join e Bool (g,b)) X)

def solve := PartialSearch.project e (guess e a S)

noncomputable def group (x : Draw) (u : Bits h) :=
  ∑ v : Bits l, coeff a S x (join e Bool (u,v))

omit [NeZero q] in
theorem grouped (x : Draw) :
    ∑ u, group e a S x u = (Pr[= x.1 | S (SearchSpectrum.insert a x.1 x.2)]).toReal := by
  rw [← inversion, ← (join e Bool).sum_comp, Fintype.sum_prod_type]
  rfl

omit [NeZero q] in
theorem restrict (x : Draw) (u : Bits h) :
    group e a S x u =
      (∑ w, (Parity.walsh u w : ℝ) * response a S x (Parity.extendMask e w)) /
        (Fintype.card (Bits h) : ℝ) := by
  unfold group coeff
  rw [← Finset.sum_div, Finset.sum_comm, ← (join e Bool).sum_comp,
    Fintype.sum_prod_type, Parity.bits_card e]
  have aux (w : Bits h) (y : Bits l) :
      (∑ v : Bits l, (Parity.walsh (join e Bool (u,v)) (join e Bool (w,y)) : ℝ) *
        response a S x (join e Bool (w,y))) =
      if y = Parity.emptyBits then
        ((Parity.walsh u w : ℝ) * response a S x (Parity.extendMask e w)) *
        Fintype.card (Bits l) else 0 := by
    simp only [Parity.walsh_join, Int.cast_mul, ← Finset.sum_mul, ← Finset.mul_sum,
      Parity.orthogonal]
    split <;> simp_all [Parity.extendMask, mul_right_comm]
  simp only [aux, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.sum_mul]
  exact mul_div_mul_right _ _ (by positivity)

theorem combine_eq (s : Bits d) (w : Bits h) :
    Parity.combine s (Parity.extendMask e w) =
      join e Bool (Parity.flipBy ((join e Bool).symm s).1 w, PartialSearch.known e s) := by
  funext i
  obtain ⟨j,rfl⟩ := e.surjective i
  cases j <;> simp [Parity.extendMask, Parity.emptyBits, Parity.flipBy, Parity.combine,
    PartialSearch.known, join]

omit [NeZero q] in
theorem group_le (x : Draw) (u : Bits h) :
    |group e a S x u| ≤ (Pr[= x.1 | guess e a S (PartialSearch.known e x.1) x.2]).toReal := by
  unfold guess
  rw [restrict, BlockBinary.probOutput_bind_uniform_fintype_toReal, abs_div, Nat.abs_cast]
  conv_rhs => rw [← Equiv.sum_comp (Parity.flipBy ((join e Bool).symm x.1).1)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun w _ ↦ ?_
  rw [abs_mul, abs_of_nonneg (show 0 ≤ response a S x _ from ENNReal.toReal_nonneg)]
  rcases Parity.unit u w with he|he <;> simp [he, response, combine_eq]

variable (T : Bits d × BatchTranscript (ZMod q) d (d.choose 2) → Finset (Bits h))

noncomputable def mass :=
  expectation (Pair.instanceDraw d N χ) (fun x ↦ ∑ u ∈ T x, |group e a S x u|)

theorem mass_le (B : ℕ) (ht : ∀ x, (T x).card ≤ B) :
    mass e a χ S T ≤ B * RandomCheck.score (solve e a S) χ := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (PartialSearch.project_le e χ (guess e a S)) (Nat.cast_nonneg B))
  unfold mass PartialSearch.success
  rw [← expectation_const_mul]
  refine Span.mono_E _ fun x ↦ ?_
  refine (Finset.sum_le_sum fun u (_ : u ∈ T x) ↦ group_le e a S x u).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (ht x)) ENNReal.toReal_nonneg

noncomputable def tail :=
  expectation (Pair.instanceDraw d N χ) (fun x ↦ ∑ u ∈ (T x)ᶜ, group e a S x u)

theorem residual :
    |expectation (Query.joint a χ d) (fun x ↦ (Pr[= x.1 | S x.2]).toReal) - tail e a χ S T| ≤
      mass e a χ S T := by
  rw [expectation_congr_evalDist (diagonal (d := d) a χ), expectation_map]
  unfold tail mass expectation
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
  dsimp only
  rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, ← grouped e a S x,
    ← Finset.sum_add_sum_compl (T x), add_sub_cancel_right]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) ENNReal.toReal_nonneg

end FormalProof4FHE.LWE.GSWOneCircular.SearchFiber
