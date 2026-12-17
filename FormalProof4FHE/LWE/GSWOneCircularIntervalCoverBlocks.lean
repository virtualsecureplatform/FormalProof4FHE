import FormalProof4FHE.LWE.GSWOneCircularFractionFamily
import FormalProof4FHE.LWE.GSWOneCircularIntervalCoverPair

/-! # Independent public mask trials from a single binary LWE batch -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.IntervalCover
open GSWSampling GSWStoredSecurityView Prediction Reduction WeakCompiler BoundedMoment

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity (Candidate)

def blocks (k r m : ℕ) : Fraction.Masks k (m*r) ≃ (Fin m → Fraction.Masks k r) where
  toFun A b i j := A i (finProdFinEquiv (b,j))
  invFun A i j := A (finProdFinEquiv.symm j).1 i (finProdFinEquiv.symm j).2
  left_inv A := by
    ext i j
    obtain ⟨⟨b,c⟩,rfl⟩ := finProdFinEquiv.surjective j
    simp
  right_inv A := by funext b; ext i j; simp

theorem independent (k r m : ℕ) (F : Fraction.Masks k r → Prop) :
    Pr[fun x ↦ ∀ b, F (blocks k r m x.2.1 b) |
      Pair.instanceDraw (dimension k) (m*r) (narrow k)] =
    Pr[F | $ᵗ Fraction.Masks k r] ^ m := by
  have hh := evalDist_map_eq_of_evalDist_eq (Fraction.masks_uniform k (m*r)) (blocks k r m)
  have he := hh.trans ((evalDist_map_bijective_uniform_cross (α := Fraction.Masks k (m*r))
    (β := Fin m → Fraction.Masks k r) (blocks k r m)
    (blocks k r m).bijective).trans (FiniteProduct.evalDist_sampleIID_uniform m).symm)
  let P := fun A : Fin m → Fraction.Masks k r ↦ ∀ b, F (A b)
  have hp := probEvent_congr' (p := P) (q := P) (fun _ _ ↦ Iff.rfl) he
  rw [probEvent_map, probEvent_map] at hp
  refine hp.trans ?_
  rw [show Pr[P | ProbComp.sampleIID m ($ᵗ Fraction.Masks k r)] =
      ∏ _ : Fin m, Pr[F | $ᵗ Fraction.Masks k r] from
    FiniteProduct.probEvent_fin_mOfFn_forall m (fun _ ↦ $ᵗ Fraction.Masks k r) (fun _ ↦ F)]
  simp

theorem repetition {e s : ℝ} (he : 0 ≤ e) (hs : 0 ≤ s) (ht : s + e = 1)
    {p d : ℕ} (hp : 1 ≤ p * s) : (d:ℝ)^2 * e^(d^2*p) ≤ 1 := by
  have hb : (1+s)*e ≤ 1 := by nlinarith [sq_nonneg s]
  have hl : (d:ℝ)^2 ≤ (1+s)^(d^2*p) := by
    refine le_trans ?_ (one_add_mul_le_pow (by linarith : -2 ≤ s) (d^2*p))
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hp (sq_nonneg (d:ℝ))]
  refine (mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ e^(d^2*p))).trans ?_
  rw [← mul_pow]
  exact pow_le_one₀ (by positivity) hb

theorem retry {α : Type} [Fintype α] [SampleableType α] (P : α → Prop) {p d : ℕ}
    (hp : 1 ≤ (p:ℝ) * Pr[P | $ᵗ α].toReal) :
    (d:ℝ)^2 * (Pr[fun x ↦ ¬P x | $ᵗ α] ^ (d^2*p)).toReal ≤ 1 := by
  have ht := congrArg ENNReal.toReal (probEvent_compl ($ᵗ α) P)
  rw [ENNReal.toReal_add probEvent_ne_top probEvent_ne_top] at ht
  simp only [probFailure_eq_zero, tsub_zero, ENNReal.toReal_one] at ht
  rw [ENNReal.toReal_pow]
  exact repetition ENNReal.toReal_nonneg ENNReal.toReal_nonneg ht hp

end FormalProof4FHE.LWE.GSWOneCircular.IntervalCover
