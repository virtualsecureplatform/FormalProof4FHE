import FormalProof4FHE.LWE.GSWOneCircularMaskAgreementFamily

/-! # Conditional tests for reversible transformations of a hidden LWE batch -/

open OracleComp Matrix
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport
open Restriction Prediction GSWSampling GSWSelfKey Tangent Tangent.Clique Extrapolate

variable {q d n : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
  (χ : ProbComp (ZMod q)) (D : Observer g n p) (e : Block.Pool.LayoutAt d n)

abbrev Outside (g : GSWGadget.Parameters q) (p d n : ℕ) :=
  Bits (n-d) × Masks q (n-d) (errorCount g n p)
abbrev Raw (g : GSWGadget.Parameters q) (p d n : ℕ) :=
  BatchTranscript (ZMod q) d (errorCount g n p)
abbrev Plan (g : GSWGadget.Parameters q) (p d n : ℕ) :=
  Outside g p d n → Equiv.Perm (Raw g p d n)

local notation "M" => errorCount g n p
local notation "S" => LearningWithErrors.distr (binary d (M+M) χ)
local notation "U" => LearningWithErrors.uniformDistr (binary d (M+M) χ)
local notation "R" => Raw g p d n
local notation "W" => Outside g p d n

def observe (z : W) (x : R) :=
  liftObserver g n p D (masks e (x.1,z.2), x.2 + vecMul (binaryEmbed z.1) z.2)

def move (z : W) (π : Equiv.Perm R) := observe g p D e z ∘ π

theorem uniform (z : W) (π : Equiv.Perm R) :
    score ($ᵗ R) (move g p D e z π) = score ($ᵗ R) (observe g p D e z) := by
  unfold score
  exact congrArg ENNReal.toReal (probOutput_congr (rfl : true = true)
    (evalDist_bind_bijective_uniform_cross π π.bijective (observe g p D e z)))

noncomputable def gain (z : W) (a : Bits d) (π : Equiv.Perm R) :=
  score (Twin.fixed χ M a) (move g p D e z π) - score (Twin.fixed χ M a) (observe g p D e z)

def branch (z : W) (π : Equiv.Perm R) :=
  Extrapolate.signed 0 (move g p D e z π) (observe g p D e z)

theorem conditional (z : W) (a : Bits d) (π : Equiv.Perm R) :
    delta (Twin.fixed χ M a) ($ᵗ R) (branch g p D e z π) =
      gain g p χ D e z a π / 2 := by
  rw [branch, delta_signed, delta, delta, uniform, gain]
  ring

variable (K : Plan g p d n)

def test := Color.mix fun z ↦ Twin.check (branch g p D e z (K z))

theorem energy :
    (𝔼 z, 𝔼 a, (gain g p χ D e z a (K z))^2) = 16 * delta S U (test g p D e K) := by
  rw [test, Color.mix_delta]
  simp_rw [Twin.conditional_square, conditional]
  simp only [div_pow]
  simp only [div_eq_mul_inv, ← Finset.expect_mul]
  ring

variable {N : ℕ} [NeZero N] (C : Fin N → Plan g p d n)

def pooled := draw fun j ↦ test g p D e (C j)

theorem total :
    (𝔼 z, 𝔼 a, ∑ j, (gain g p χ D e z a (C j z))^2) =
      16 * (N:ℝ) * delta S U (pooled g p D e C) := by
  simp only [Finset.expect_sum_comm, energy, pooled, delta_draw, ← Finset.mul_sum]
  have hn : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  field_simp

theorem select_bound (i : Outside g p d n → Bits d → Fin N) :
    (𝔼 z, 𝔼 a, |gain g p χ D e z a (C (i z a) z)|)^2 ≤
      16 * (N:ℝ) * LearningWithErrors.realAdvantage (binary d (M+M) χ) (pooled g p D e C) := by
  rw [advantage_eq_boolDistAdvantage]
  refine (Tangent.mean_square _).trans ?_
  refine le_trans (b := 𝔼 z, 𝔼 a, ∑ j, (gain g p χ D e z a (C j z))^2)
    (Finset.expect_le_expect fun z _ ↦ (Tangent.mean_square _).trans
      (Finset.expect_le_expect fun a _ ↦ ?_)) ?_
  · rw [sq_abs]
    exact Finset.single_le_sum (f := fun j ↦ (gain g p χ D e z a (C j z))^2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (i z a))
  rw [total]
  exact mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)

def target (z : W) (a : Bits d) : Equiv.Perm R :=
  Equiv.addRight (0, Direct.signal g p (join e Bool (a,z.1)) ∅)

theorem actual (z : W) (a : Bits d) :
    gain g p χ D e z a (target g p e z a) =
      𝔼 A, contrast (fun s ↦ Direct.signal g p s ∅)
        (smooth g p χ D (masks e (A,z.2))) (join e Bool (a,z.1)) (masks e (A,z.2)) := by
  simp only [gain, score, Twin.fixed, bind_assoc, pure_bind]
  rw [BlockBinary.probOutput_bind_uniform_fintype_toReal,
    BlockBinary.probOutput_bind_uniform_fintype_toReal,
    ← Fintype.expect_eq_sum_div_card, ← Fintype.expect_eq_sum_div_card,
    ← Finset.expect_sub_distrib]
  refine Finset.expect_congr rfl fun A _ ↦ ?_
  simp only [contrast, smooth, move, Function.comp_apply, observe, target, Equiv.coe_addRight,
    Prod.mk_add_mk, add_zero, joined]
  simp only [add_left_comm, add_comm]

theorem origin : Direct.curve g p χ D ∅ =
    𝔼 z, 𝔼 a, gain g p χ D e z a (target g p e z a) := by
  let F (x : Masks q n M) (s : Bits n) :=
    contrast (fun y ↦ Direct.signal g p y ∅) (smooth g p χ D x) s x
  rw [Mask.signed]
  change (𝔼 x, 𝔼 s, F x s) = _
  have hs (x : Masks q n M) : (𝔼 s, F x s) =
      𝔼 b, 𝔼 a, F x (join e Bool (a,b)) := by
    rw [← Fintype.expect_equiv (join e Bool) (fun y ↦ F x (join e Bool y)) _ (fun _ ↦ rfl),
      ← Finset.univ_product_univ, Finset.expect_product, Finset.expect_comm]
  simp_rw [hs]
  rw [Finset.expect_comm]
  conv_rhs => rw [← Finset.univ_product_univ, Finset.expect_product]
  refine Finset.expect_congr rfl fun b _ ↦ ?_
  let J := masks (q := q) (m := M) e
  rw [← Fintype.expect_equiv J (fun y ↦ 𝔼 a, F (J y) (join e Bool (a,b))) _ (fun _ ↦ rfl),
    ← Finset.univ_product_univ, Finset.expect_product, Finset.expect_comm]
  refine Finset.expect_congr rfl fun B _ ↦ ?_
  rw [Finset.expect_comm]
  exact Finset.expect_congr rfl fun a _ ↦ (actual g p χ D e (b,B) a).symm

noncomputable def residual (i : W → Bits d → Fin N) :=
  𝔼 z, 𝔼 a, (gain g p χ D e z a (target g p e z a) - gain g p χ D e z a (C (i z a) z))

theorem bound (i : W → Bits d → Fin N) :
    (Direct.curve g p χ D ∅ - residual g p χ D e C i)^2 ≤
      16 * (N:ℝ) * LearningWithErrors.realAdvantage (binary d (M+M) χ) (pooled g p D e C) := by
  rw [origin g p χ D e, residual]
  simp only [Finset.expect_sub_distrib, sub_sub_cancel]
  refine le_trans ?_ (select_bound g p χ D e C i)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((Finset.abs_expect_le _ _).trans
    (Finset.expect_le_expect fun _ _ ↦ Finset.abs_expect_le _ _)) _

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport
