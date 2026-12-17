import FormalProof4FHE.LWE.GSWOneCircularHintLineSigned

/-! # A uniform public benchmark for every first mask and every shared factor -/

open OracleComp
open scoped FormalProof4FHE ENNReal Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.Hint.Line.Rank.Project.Signed
open Recycle Tensor.Difference IntervalCover Retry
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

def countAt (k : ℕ) := scale k ^ 2 * dimension k + 2 * k

noncomputable def countPoly : Polynomial ℕ :=
  (Polynomial.X+1)^2 * (2 * (Polynomial.X+1)^5) + 2*Polynomial.X

theorem count_eval (k : ℕ) : countPoly.eval k = countAt k := by
  simp [countPoly,countAt,binaryDimension,scale]

def allowance (k : ℕ) := countAt k * narrowPrecision k + 1 + dimension k

theorem slack : ∀ᶠ k in Filter.atTop, 2^(k*k) * allowance k ≤ precision k / 2 := by
  let t : Polynomial ℕ := Polynomial.X + 1
  filter_upwards [eventually_ready, eventually_polynomial_lt
    (2*(countPoly * t^4 + 1 + 2*t^5))] with k hk hp
  have hb : 2 * allowance k ≤ 2^k := by
    simpa only [allowance,t,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_ofNat,count_eval,
      narrowPrecision,Tensor.dim_eq,scale] using hp.le
  rw [Nat.le_div_iff_mul_le (by decide), mul_assoc, mul_comm (allowance k)]
  refine (Nat.mul_le_mul_left _ hb).trans ?_
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  have ht := hk.2
  unfold scale at *
  exact Nat.le_sub_of_add_le (by nlinarith)

abbrev TailAt (k : ℕ) := Fraction.Masks k (countAt k)

theorem rare (k : ℕ) (F : TailAt k → Prop)
    (h : ∀ A : Recycle.Table (VecAt k) (countAt k), coversAll A → ¬ F (rows A)) :
    Pr[F | $ᵗ TailAt k].toReal ≤ ((2:ℝ)^k)⁻¹ := by
  have he := evalDist_map_bijective_uniform_cross
    (α := Recycle.Table (VecAt k) (countAt k)) (β := TailAt k) rows rows.bijective
  rw [← probEvent_congr' (p := F) (q := F) (fun _ _ ↦ Iff.rfl) he,probEvent_map]
  refine (Tensor.Difference.failure (fun A ↦ F (rows A)) h).trans ?_
  simp only [Vec,Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow,
    countAt,modulus,Nat.cast_ofNat,← pow_mul]
  rw [mul_comm 2 k, pow_add, pow_mul (2:ℝ) k 2, ← div_div, div_self (by positivity),
    Real.sqrt_div (by norm_num),Real.sqrt_one,Real.sqrt_sq (by positivity),one_div]

def missing (k : ℕ) (B : TailAt k) :=
  ¬ ∀ (c : VecAt k) (u v : Fin (dimension k)) (W : ℕ) (a : Fin (dimension k) → ℤ)
    (K : ℕ), ∃ D : Mixed.Normal.Data (dimension k) (countAt k+1),
      objective (prepend c B,0) D u v W a K (narrowPrecision k) ≤ modulus k * allowance k

theorem simultaneous (k : ℕ) :
    Pr[missing k | $ᵗ TailAt k].toReal ≤ ((2:ℝ)^k)⁻¹ := by
  refine rare k _ fun A ha h ↦ h ?_
  intro c u v W a K
  exact feasible A c u v W _ ha a K

end FormalProof4FHE.LWE.GSWOneCircular.Hint.Line.Rank.Project.Signed
