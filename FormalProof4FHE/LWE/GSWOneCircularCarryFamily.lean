import FormalProof4FHE.LWE.GSWOneCircularCarry

/-! # Wrap-count interpolation at the actual GSW parameters

Even the largest canonical coefficient in every helper position is
admissible for any polynomial number of helpers. -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Carry
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

def divisor (k : ℕ) := 2 ^ (2 * scale k)

theorem factorization (k : ℕ) (hk : 1 ≤ k) :
    modulus k = divisor k * weight k := by
  unfold modulus divisor weight
  rw [← pow_add, Nat.add_sub_of_le (by unfold scale; nlinarith : 2 * scale k ≤ scale k ^ 2)]

theorem budget (P : Polynomial ℕ) :
    ∀ᶠ k in Filter.atTop,
      P.eval k * (divisor k * (dimension k + 1 + narrowPrecision k)) ≤ tolerance k := by
  let B := P * (2 * (Polynomial.X + 1) ^ 5 + 1 + (Polynomial.X + 1) ^ 4)
  filter_upwards [eventually_polynomial_lt B, Filter.eventually_ge_atTop 6] with k h hk
  have hb : B.eval k = P.eval k * (dimension k + 1 + narrowPrecision k) := by
    simp [B, dimension, RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension, binaryDimension, narrowPrecision, scale]
  rw [hb] at h
  rw [mul_left_comm, divisor, tolerance]
  refine (Nat.mul_le_mul_left _ h.le).trans ?_
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have hh : 7 * scale k ≤ scale k ^ 2 := by unfold scale; nlinarith
  have : k ≤ scale k := Nat.le_succ k
  omega

abbrev Interpolator (k r : ℕ) :=
  BatchTranscript (ZMod (modulus k)) (dimension k) r → Rule (divisor k) (dimension k) r

variable {rows : ℕ → ℕ} (I : ∀ k, Interpolator k (rows k))

def algorithm (k : ℕ) : Algorithm k (rows k) := fun X ↦ compile X (weight k) (I k X)

noncomputable def failure (k : ℕ) : ℝ≥0∞ :=
  Pr[fun x ↦ ¬fits x.1 x.2 (I k x.2) (first k) (second k) |
    Pair.instanceDraw (dimension k) (rows k) (narrow k)]

theorem error_bound (k : ℕ) (x : (Fin (dimension k) → Bool) ×
    BatchTranscript (ZMod (modulus k)) (dimension k) (rows k))
    (hx : x ∈ support (Pair.instanceDraw (dimension k) (rows k) (narrow k))) :
    ∀ j, (error x.1 x.2 j).natAbs ≤ narrowPrecision k := by
  simp only [Pair.instanceDraw, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hx
  obtain ⟨bits, _, A, _, e, he, rfl⟩ := hx
  intro j
  simp only [error, Pi.add_apply, add_sub_cancel_left]
  exact narrow_support_bound k _ (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ e he j)

theorem transfer (P : Polynomial ℕ) (hr : ∀ᶠ k in Filter.atTop, rows k ≤ P.eval k)
    (hi : negligible (failure I)) : negligible (pairError (algorithm I)) := by
  refine negligible_of_eventuallyLE ?_ hi
  filter_upwards [budget P, hr, Filter.eventually_ge_atTop 1] with k hb hk hpos
  apply probEvent_mono
  intro x hx hf hfit
  have he := compile_bound x.1 x.2 (I k x.2) (factorization k hpos)
    (by unfold divisor; positivity) _ (error_bound k x hx) (first k) (second k) hfit
  apply Nat.not_lt_of_ge ((Nat.mul_le_mul_right _ hk).trans hb)
  refine lt_of_lt_of_le ?_ he
  simpa only [algorithm, Pair.fails, weight, Nat.cast_pow, Nat.cast_ofNat, cutoff] using hf

theorem circular_of_interpolation (P : Polynomial ℕ)
    (hr : ∀ᶠ k in Filter.atTop, rows k ≤ P.eval k) (hi : negligible (failure I))
    (D : ∀ k, ViewObserver k)
    (hreal : negligible (fun k ↦ ENNReal.ofReal (realCost (algorithm I) D k)))
    (hzero : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k))) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k))) :=
  circular_of_pair (algorithm I) D (transfer I P hr hi) hreal hzero

end FormalProof4FHE.LWE.GSWOneCircular.Carry
