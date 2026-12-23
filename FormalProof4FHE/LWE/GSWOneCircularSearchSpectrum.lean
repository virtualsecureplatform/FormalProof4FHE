import FormalProof4FHE.LWE.GSWOneCircularRandomCheck
import FormalProof4FHE.LWE.GSWOneCircularWalsh

/-! # One LWE test bounds every Walsh coefficient of conditional solver success -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.SearchSpectrum
open Prediction Parity BoundedMoment Recycle

variable {q d : ℕ} [NeZero q] (a : ℕ) (χ : ProbComp (ZMod q))
local notation "N" => d.choose 2
local notation "Raw" => BatchTranscript (ZMod q) d (d.choose 2)
local notation "Draw" => Bits d × Raw

def insert (g : Bits d) (X : Raw) : Raw := (X.1, X.2 + Triangle.signal a g)

theorem diagonal :
    evalDist (Query.joint a χ d) =
      evalDist ((fun x ↦ (x.1, insert a x.1 x.2)) <$> Pair.instanceDraw d N χ) := by
  simp only [Query.joint, Pair.instanceDraw, map_eq_bind_pure_comp, Function.comp_def,
    bind_assoc, pure_bind]
  refine evalDist_bind_congr' _ fun s ↦ ?_
  conv_rhs => rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun f ↦ ?_
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross rows rows.bijective]
  simp only [Query.fixed, encode, batch, insert, add_assoc]

variable (S : BatchTranscript (ZMod q) d (d.choose 2) → ProbComp (Bits d))

def blind (X : Raw) := ($ᵗ Bits d) >>= fun g ↦ S (insert a g X)

noncomputable def response (x : Draw) (w : Bits d) :=
  (Pr[= x.1 | S (insert a (combine x.1 w) x.2)]).toReal

noncomputable def coeff (x : Draw) (z : Bits d) :=
  (∑ w, (walsh z w : ℝ) * response a S x w) / (Fintype.card (Bits d) : ℝ)

omit [NeZero q] in
theorem inversion (x : Draw) :
    ∑ z, coeff a S x z = (Pr[= x.1 | S (insert a x.1 x.2)]).toReal := by
  unfold coeff
  rw [← Finset.sum_div, Finset.sum_comm]
  simp only [← Finset.sum_mul, orthogonal, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [mul_div_cancel_left₀ _ (by positivity)]
  have he : combine x.1 emptyBits = x.1 := by funext i; simp [combine, emptyBits]
  simp [response, he]

omit [NeZero q] in
theorem coeff_le (x : Draw) (z : Bits d) :
    |coeff a S x z| ≤ (Pr[= x.1 | blind a S x.2]).toReal := by
  unfold coeff blind
  rw [BlockBinary.probOutput_bind_uniform_fintype_toReal, ← Equiv.sum_comp (flipBy x.1) (fun g ↦ (Pr[= x.1 | S (insert a g x.2)]).toReal),
    abs_div, Nat.abs_cast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun w _ ↦ ?_
  change |(walsh z w : ℝ) * response a S x w| ≤ response a S x w
  have hp : 0 ≤ response a S x w := ENNReal.toReal_nonneg
  rcases Parity.unit z w with he|he <;> simp [he, abs_of_nonneg hp]

noncomputable def mass (T : Draw → Finset (Bits d)) :=
  expectation (Pair.instanceDraw d N χ) (fun x ↦ ∑ z ∈ T x, |coeff a S x z|)

theorem mass_le (T : Draw → Finset (Bits d)) (B : ℕ) (ht : ∀ x, (T x).card ≤ B) :
    mass a χ S T ≤ B * RandomCheck.score (blind a S) χ := by
  unfold mass RandomCheck.score
  rw [← expectation_const_mul]
  refine Span.mono_E _ fun x ↦ ?_
  refine (Finset.sum_le_sum fun z (_ : z ∈ T x) ↦ coeff_le a S x z).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (ht x)) ENNReal.toReal_nonneg

noncomputable def tail (T : Draw → Finset (Bits d)) :=
  expectation (Pair.instanceDraw d N χ) (fun x ↦ ∑ z ∈ (T x)ᶜ, coeff a S x z)

theorem residual (T : Draw → Finset (Bits d)) :
    |expectation (Query.joint a χ d) (fun x ↦ (Pr[= x.1 | S x.2]).toReal) - tail a χ S T| ≤
      mass a χ S T := by
  rw [expectation_congr_evalDist (diagonal (d := d) a χ), expectation_map]
  unfold tail mass expectation
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
  dsimp only
  rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, ← inversion a S x,
    ← Finset.sum_add_sum_compl (T x), add_sub_cancel_right]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) ENNReal.toReal_nonneg

end FormalProof4FHE.LWE.GSWOneCircular.SearchSpectrum
