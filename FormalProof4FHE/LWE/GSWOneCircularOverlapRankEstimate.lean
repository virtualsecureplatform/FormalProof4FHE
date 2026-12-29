import FormalProof4FHE.LWE.GSWOneCircularSubsetRowsSigns
import FormalProof4FHE.LWE.GSWOneCircularPivotSpectrumMatrix

/-! # Estimating an arbitrary matrix against the Walsh rows -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.OverlapRank
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open Switch.Slice (coefficient)

/-! ## A rank deficit bound for approximation of a scalar identity -/

section

variable {n : ℕ}
local notation "K" => Bits n
local notation "sz" => (Fintype.card (Bits n) : ℝ)
local notation "Mat" => Matrix (Bits n) (Bits n) ℝ

theorem cross {r t e : ℝ} (a : ℝ) (hr : 0 ≤ r) (he : 0 ≤ e) (hs : t^2 ≤ r*e) :
    2*a*t ≤ e+r*a^2 := by
  rcases hr.eq_or_lt with h|h
  · subst r
    have ht : t = 0 := by nlinarith
    simpa only [ht,zero_mul,mul_zero,add_zero] using he
  apply le_of_mul_le_mul_left _ h
  nlinarith only [sq_nonneg (r*a-t),hs]

theorem deficit (A : Mat) (a : ℝ) :
    (sz - A.rank)*a^2 ≤ ∑ s, ∑ x, (A s x - if s = x then a else 0)^2 := by
  have ht : (∑ s, A s s)^2 ≤ (A.rank:ℝ) * ∑ s, ∑ x, (A s x)^2 := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) _).trans
      (PivotSpectrum.trace_bound A)
  have hc := cross a (Nat.cast_nonneg A.rank) (by positivity) ht
  have row (s : K) :
      (∑ x, (A s x - if s = x then a else 0)^2) =
        (∑ x, (A s x)^2) + a^2 - 2*a*A s s := by
    have ent (x : K) : (A s x - if s = x then a else 0)^2 =
        (A s x)^2 + (if s = x then a^2 else 0) - (if s = x then 2*a*A s x else 0) := by
      split <;> ring
    simp only [ent,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte]
  simp only [row,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  linarith

end

/-! ## Shared real rank against all Walsh rows -/

section

variable {n : ℕ}
local notation "K" => Bits n
local notation "sz" => (Fintype.card (Bits n) : ℝ)
local notation "Mat" => Matrix (Bits n) (Bits n) ℝ

theorem coefficient_sign (s t : K) (a : ℝ) :
    coefficient (fun x ↦ (Parity.walsh s x : ℝ)*a) t = if s = t then a else 0 := by
  have hw (i x : K) : Parity.walsh i x = Parity.walsh x i := by
    simp [Parity.walsh,Bool.and_comm]
  simp only [coefficient,← mul_assoc,Fintype.expect_eq_sum_div_card,← Finset.sum_mul,
    hw t,hw s,SearchFiber.orthogonal,@eq_comm _ t s]
  split <;> simp

theorem row (A : Mat) (s : K) (a : ℝ) :
    (∑ t, (PivotSpectrum.transform A s t - if s = t then a else 0)^2) =
      𝔼 x, (A s x - (Parity.walsh s x : ℝ)*a)^2 := by
  rw [← PivotSpectrum.parseval (fun x ↦ A s x - (Parity.walsh s x : ℝ)*a)]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← coefficient_sign]
  simp only [PivotSpectrum.transform,Matrix.of_apply,coefficient,mul_sub,
    Finset.expect_sub_distrib]

theorem against (A : Mat) (a : ℝ) :
    (sz - A.rank)/sz*a^2 ≤ 𝔼 s, 𝔼 x, (A s x - (Parity.walsh s x : ℝ)*a)^2 := by
  have he := deficit (PivotSpectrum.transform A) a
  simp_rw [row] at he
  rw [div_mul_eq_mul_div,Fintype.expect_eq_sum_div_card]
  refine div_le_div_of_nonneg_right (le_trans ?_ he) (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_right
    (sub_le_sub_left (Nat.cast_le.mpr (PivotSpectrum.rank A)) _) (sq_nonneg _)

theorem shared {X : Type} (A : Matrix X K ℝ) (f : K → X) (a : ℝ) :
    (sz - A.rank)/sz*a^2 ≤ 𝔼 s, 𝔼 x, (A (f s) x - (Parity.walsh s x : ℝ)*a)^2 := by
  refine le_trans ?_ (against (A.submatrix f id) a)
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (sub_le_sub_left (Nat.cast_le.mpr (Matrix.rank_submatrix_le A f id)) _) (Nat.cast_nonneg _))
    (sq_nonneg _)

end

/-! ## Mean square approximation with different table laws for each secret -/

section

variable {n : ℕ}
local notation "K" => Bits n
local notation "sz" => (Fintype.card (Bits n) : ℝ)

variable {X : Type} [Fintype X]

theorem commute (μ : ProbComp X) (g : X → K → ℝ) :
    (expectation μ fun Y ↦ 𝔼 x, g Y x) = 𝔼 x, expectation μ fun Y ↦ g Y x := by
  simp only [expectation,Fintype.expect_eq_sum_div_card,← mul_div_assoc,← Finset.sum_div,
    Finset.mul_sum]
  rw [Finset.sum_comm]

theorem sampled (A : Matrix X K ℝ) (μ : K → ProbComp X) (a : ℝ) :
    (sz - A.rank)/sz*a^2 ≤
      𝔼 s, 𝔼 x, expectation (μ s) fun Y ↦ (A Y x - (Parity.walsh s x : ℝ)*a)^2 := by
  let g (s : K) (Y : X) (x : K) := (A Y x - (Parity.walsh s x : ℝ)*a)^2
  choose f hf using fun s ↦ RowCenter.witness (μ s) (fun Y ↦ 𝔼 x, g s Y x) _ le_rfl
  refine (shared A f a).trans (Finset.expect_le_expect fun s _ ↦ ?_)
  exact (hf s).trans_eq (commute (μ s) (g s))

noncomputable def error (μ : K → ProbComp X) (A D : Matrix X K ℝ) :=
  𝔼 s, 𝔼 x, expectation (μ s) fun Y ↦ (A Y x - D Y x)^2

theorem approximate (A D : Matrix X K ℝ) (μ : K → ProbComp X) (a c : ℝ)
    (hc : ∀ s x, (expectation (μ s) fun Y ↦ (D Y x - (Parity.walsh s x : ℝ)*a)^2) ≤ c) :
    (sz - A.rank)/sz*a^2 ≤ 2*(error μ A D + c) := by
  have ht (s x : K) :
      (expectation (μ s) fun Y ↦ (A Y x - (Parity.walsh s x : ℝ)*a)^2) ≤
        2*((expectation (μ s) fun Y ↦ (A Y x - D Y x)^2) + c) := by
    have h (y z t : ℝ) : (y-t)^2 ≤ 2*((y-z)^2 + (z-t)^2) := by
      nlinarith only [sq_nonneg (y-2*z+t)]
    refine (Span.mono_E (μ s) fun Y ↦ h (A Y x) (D Y x) ((Parity.walsh s x : ℝ)*a)).trans ?_
    rw [expectation_const_mul,expectation_add]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (hc s x)) (by norm_num)
  refine (sampled A μ a).trans ?_
  refine le_trans (Finset.expect_le_expect fun s _ ↦
    Finset.expect_le_expect fun x _ ↦ ht s x) ?_
  simp only [error,← Finset.mul_expect,Finset.expect_add_distrib,
    Finset.expect_const Finset.univ_nonempty,le_refl]

end

end FormalProof4FHE.LWE.GSWOneCircular.OverlapRank
