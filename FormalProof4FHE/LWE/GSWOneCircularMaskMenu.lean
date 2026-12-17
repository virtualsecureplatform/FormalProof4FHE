import FormalProof4FHE.LWE.GSWOneCircularMaskPoolApprox
import FormalProof4FHE.LWE.GSWOneCircularTangentConditional

/-! # Conditional affine simulation on the entire stored batch -/

open OracleComp Matrix
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Menu
open Restriction Prediction GSWSampling GSWSelfKey Tangent Extrapolate

variable {q d n : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
local notation "M" => errorCount g n p
local notation "Mat" => Masks q n M
local notation "V" => (Fin M → ZMod q)
local notation "Raw" => BatchTranscript (ZMod q) d M

structure Model (g : GSWGadget.Parameters q) (p d n : ℕ) where
  layout : Block.Pool.LayoutAt d n
  slope : Bits (n-d) → Masks q n (errorCount g n p)
  offset : Bits (n-d) → Fin (errorCount g n p) → ZMod q

variable (χ : ProbComp (ZMod q)) (D : Observer g n p) (E : Model g p d n)

def phase (s : Bits n) :=
  let b := ((join E.layout Bool).symm s).2
  vecMul (binaryEmbed s) (E.slope b) + E.offset b

noncomputable def value (s : Bits n) (z : V) :=
  𝔼 A : Mat, smooth g p χ D A (vecMul (binaryEmbed s) A + z)

noncomputable def bias (s : Bits n) :=
  value g p χ D s (phase g p E s) - value g p χ D s 0

def simulate (b : Bits (n-d)) (L : Mat) (z : V) (X : Raw) := do
  let B ← $ᵗ Masks q (n-d) M
  liftObserver g n p D (masks E.layout (X.1,B) - L, X.2 + vecMul (binaryEmbed b) B + z)

variable (a : Bits d) (b : Bits (n-d))
local notation "s₀" => join E.layout Bool (a,b)

theorem fixed_score (L : Mat) (z : V) :
    score (Twin.fixed χ M a) (simulate g p D E b L z) =
      value g p χ D s₀ (vecMul (binaryEmbed s₀) L + z) := by
  let J := (masks (q := q) (m := M) E.layout).trans (Equiv.subRight L)
  have he : evalDist (Twin.fixed χ M a >>= simulate g p D E b L z) =
      evalDist (do
        let A ← $ᵗ Mat
        let t ← ProbComp.sampleIID M χ
        liftObserver g n p D (A, vecMul (binaryEmbed s₀) A +
          (vecMul (binaryEmbed s₀) L + z) + t)) := by
    simp only [Twin.fixed, simulate, bind_assoc, pure_bind]
    conv_rhs => rw [← split_draw J]
    refine evalDist_bind_congr' _ fun A ↦ ?_
    rw [evalDist_bind_bind_swap]
    refine evalDist_bind_congr' _ fun B ↦ ?_
    refine evalDist_bind_congr' _ fun t ↦ ?_
    simp only [J, Equiv.trans_apply, show ∀ x, (Equiv.subRight L) x = x - L from fun _ ↦ rfl, vecMul_sub, joined]
    rw [show vecMul (binaryEmbed a) A + t + vecMul (binaryEmbed b) B + z =
      vecMul (binaryEmbed a) A + vecMul (binaryEmbed b) B -
        vecMul (binaryEmbed s₀) L + (vecMul (binaryEmbed s₀) L + z) + t by abel]
  rw [score, probOutput_congr rfl he, BlockBinary.probOutput_bind_uniform_fintype_toReal,
    ← Fintype.expect_eq_sum_div_card]
  rfl

theorem uniform_score (L : Mat) (z : V) :
    score ($ᵗ Raw) (simulate g p D E b L z) = score (ideal g n p) D := by
  unfold score
  apply congrArg ENNReal.toReal
  apply probOutput_congr rfl
  simp only [ideal, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  rw [← split_draw (Equiv.refl (BatchTranscript (ZMod q) d M))]
  unfold simulate
  conv_rhs => rw [← split_draw (Equiv.refl (BatchTranscript (ZMod q) n M))]
  let J := (masks (q := q) (m := M) E.layout).trans (Equiv.subRight L)
  conv_rhs => rw [← split_draw J]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun B ↦ ?_
  let W := (Equiv.addRight (vecMul (binaryEmbed b) B)).trans (Equiv.addRight z)
  exact evalDist_bind_bijective_uniform_cross W W.bijective
    (fun y ↦ liftObserver g n p D (J (A,B),y))

def branch (b : Bits (n-d)) :=
  Extrapolate.signed 0 (simulate g p D E b (E.slope b) (E.offset b)) (simulate g p D E b 0 0)

theorem conditional :
    delta (Twin.fixed χ M a) ($ᵗ Raw) (branch g p D E b) = bias g p χ D E s₀ / 2 := by
  rw [branch, delta_signed, delta, delta, fixed_score, fixed_score, uniform_score, uniform_score]
  simp only [bias, phase, Equiv.symm_apply_apply, vecMul_zero, add_zero, pow_zero, one_mul]
  ring

def test := Color.mix fun b ↦ Twin.check (branch g p D E b)

local notation "S" => LearningWithErrors.distr (binary d (M+M) χ)
local notation "U" => LearningWithErrors.uniformDistr (binary d (M+M) χ)

theorem energy :
    (𝔼 s, (bias g p χ D E s)^2) = 16 * delta S U (test g p D E) := by
  rw [test, Color.mix_delta]
  simp_rw [Twin.conditional_square, conditional]
  rw [← Fintype.expect_equiv (join E.layout Bool) (fun y ↦ (bias g p χ D E
    (join E.layout Bool y))^2) _ (fun _ ↦ rfl), ← Finset.univ_product_univ, Finset.expect_product, Finset.expect_comm]
  simp only [div_pow]
  simp only [div_eq_mul_inv, ← Finset.expect_mul]
  ring

variable {N : ℕ} [NeZero N] (C : Fin N → Model g p d n) (i : Bits n → Fin N)

def pooled := draw fun j ↦ test g p D (C j)

theorem total :
    (𝔼 s, ∑ j, (bias g p χ D (C j) s)^2) = 16 * (N:ℝ) * delta S U (pooled g p D C) := by
  rw [Finset.expect_sum_comm, pooled, delta_draw]
  simp_rw [energy, ← Finset.mul_sum]
  have hn : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  field_simp

noncomputable def discrepancy :=
  𝔼 s, (value g p χ D s (Clique.Direct.signal g p s ∅) - value g p χ D s (phase g p (C (i s)) s))

theorem selection :
    (Clique.Direct.curve g p χ D ∅ - discrepancy g p χ D C i)^2 ≤
      16 * (N:ℝ) * LearningWithErrors.realAdvantage (binary d (M+M) χ) (pooled g p D C) := by
  have he : Clique.Direct.curve g p χ D ∅ - discrepancy g p χ D C i =
      𝔼 s, bias g p χ D (C (i s)) s := by
    rw [Mask.signed]
    unfold offsetMean
    rw [Finset.expect_comm, discrepancy, ← Finset.expect_sub_distrib]
    refine Finset.expect_congr rfl fun s _ ↦ ?_
    simp only [contrast, bias, value, add_zero, Finset.expect_sub_distrib]
    ring
  have h := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Bits n ↦ (1:ℝ))
    (fun s ↦ bias g p χ D (C (i s)) s)
  simp only [one_mul, one_pow, Finset.expect_const Finset.univ_nonempty] at h
  rw [he, advantage_eq_boolDistAdvantage]
  refine h.trans ((Finset.expect_le_expect fun s _ ↦ Finset.single_le_sum
    (f := fun j ↦ (bias g p χ D (C j) s)^2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (i s))).trans ?_)
  rw [total]
  exact mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Menu
