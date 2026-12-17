import FormalProof4FHE.LWE.GSWOneCircularMixedPacked
import FormalProof4FHE.LWE.GSWOneCircularTensorFamily

/-! # Approximate minimization on uniform masks suffices for the full game -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Mixed.Normal
open IntervalCover GSWSampling GSWStoredSecurityView Prediction Reduction WeakCompiler BoundedMoment
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Recycle Tensor

abbrev Input (k : ℕ) := Fraction.Masks k (width k)
abbrev Choice (k : ℕ) := Packed (modulus k) (dimension k) (width k)

def base (k : ℕ) := width k * width k * (narrowPrecision k * narrowPrecision k) + 1 + dimension k

def objective (k : ℕ) (A : Input k) (p : Choice k) :=
  score (A,0) (unpack p) (first k) (second k) (2^levelAt k) (narrowPrecision k)

theorem small_base {k : ℕ} (hk : Ready k) (hb : base k ≤ precision k) :
    2 * base k < modulus k := by
  have hf : 2 < factorBits k ^ 4 := by
    have h : 8 ≤ factorBits k := by have := (factor_bounds k).1; omega
    exact lt_of_lt_of_le (by decide : 2 < 8^4) (Nat.pow_le_pow_left h _)
  have ht : 0 < precision k := by unfold precision; positivity
  rw [← accuracy hk]
  exact (Nat.mul_le_mul_left 2 hb).trans_lt (Nat.mul_lt_mul_of_pos_right hf ht)

theorem cheap {k : ℕ} (hk : Ready k) (hb : base k ≤ precision k)
    (A : Columns k) (ha : Function.Surjective (LeftoverHash.binarySubsetSum A)) :
    ∃ p : Choice k, objective k (rows A) p ≤ modulus k * base k := by
  have he : 0 < narrowPrecision k := by unfold narrowPrecision scale; positivity
  apply (finite_iff (rows A,0) (first k) (second k) (2^levelAt k) he (small_base hk hb)).mp
  obtain ⟨C,hC⟩ := exists_pass A ha (first k) (second k) (2^levelAt k)
    (narrowPrecision k) (base k) le_rfl
  exact ⟨_, (extends_fraction _ _ _ _ _ _ _).mpr hC⟩

variable (H : ∀ k, Input k → Choice k)

def build (k : ℕ) (A : Input k) : Witness (dimension k) (width k) :=
  finish (A,0) (unpack (H k A)) (first k) (second k) (2^levelAt k)

def good (k : ℕ) (A : Input k) :=
  ∀ p : Choice k, base k * objective k A (H k A) ≤ precision k * objective k A p

theorem passes_of_good {k : ℕ} (hk : Ready k) (hb : base k ≤ precision k)
    (A : Columns k) (ha : Function.Surjective (LeftoverHash.binarySubsetSum A))
    (hg : good H k (rows A)) : passes (r := width) (build H) k (rows A) := by
  obtain ⟨p,hp⟩ := cheap hk hb A ha
  apply (finish_iff _ _ _ _ _ _ _).mpr
  apply Nat.le_of_mul_le_mul_left _ (show 0 < base k by unfold base; omega)
  exact (hg p).trans ((Nat.mul_le_mul_left _ hp).trans (le_of_eq (by ring)))

theorem rate_le {k : ℕ} (hk : Ready k) (hb : base k ≤ precision k) :
    Pr[good H k | $ᵗ Input k].toReal ≤ passRate (r := width) (build H) k + ((2:ℝ)^k)⁻¹ := by
  classical
  let F := passes (r := width) (build H) k
  let Bad := fun A : Columns k ↦ good H k (rows A) ∧ ¬ F (rows A)
  have hbnd : Pr[Bad | $ᵗ Columns k].toReal ≤ ((2:ℝ)^k)⁻¹ := by
    refine (failure_bound Bad (fun A ha h ↦ h.2 (passes_of_good H hk hb A ha h.1))).trans ?_
    simp only [Vec, Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow,
      width, modulus, Nat.cast_ofNat, ← pow_mul]
    exact scaled_loss _ _
  have he (P : Input k → Prop) : Pr[P | $ᵗ Input k] =
      Pr[fun A ↦ P (rows A) | $ᵗ Columns k] := by
    have hh := evalDist_map_bijective_uniform_cross (α := Columns k) (β := Input k)
      rows rows.bijective
    rw [← probEvent_congr' (p := P) (q := P) (fun _ _ ↦ Iff.rfl) hh, probEvent_map]
  unfold passRate
  rw [he, he]
  have hu := probEvent_or_le ($ᵗ Columns k) (fun A ↦ F (rows A)) Bad
  refine le_trans ?_ (add_le_add le_rfl hbnd)
  rw [← ENNReal.toReal_add probEvent_ne_top probEvent_ne_top]
  apply ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨probEvent_ne_top,probEvent_ne_top⟩)
  refine le_trans ?_ hu
  apply probEvent_mono
  intro A _ h
  exact or_iff_not_imp_left.mpr (fun hn ↦ ⟨h,hn⟩)

theorem factor_lower : ∀ᶠ k in Filter.atTop,
    2^(k*k) * base k ≤ precision k := by
  let t : Polynomial ℕ := Polynomial.X + 1
  filter_upwards [eventually_ready, eventually_polynomial_lt
    (widthPoly * widthPoly * (t^4 * t^4) + 1 + 2*t^5)] with k hk hp
  have hb : base k ≤ 2^k := by
    simpa only [base, t, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat, width_eval,
      narrowPrecision, dim_eq, scale] using hp.le
  refine (Nat.mul_le_mul_left _ hb).trans ?_
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  have ht := hk.2
  unfold scale at *
  exact Nat.le_sub_of_add_le (by nlinarith)

theorem circular_of_approximation (P : Polynomial ℕ) (D : ∀ k, ViewObserver k)
    (hp : ∀ᶠ k in Filter.atTop,
      2 ≤ ((P.eval k:ℕ):ℝ) * Pr[good H k | $ᵗ Input k].toReal)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroGap D k)))
    (hc : ∀ j, negligible (fun k ↦ ENNReal.ofReal (binaryGap
      (IntervalCover.plan (r := fun u ↦ trials P u * width u)
        (solve (r := width) (build H) P)) (candidate D j) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (noise k) (D k))) := by
  refine Mixed.circular_of_certificates (r := width) (build H) P D ?_ hz hc
  filter_upwards [hp, eventually_ready, budget_ok, eventually_polynomial_lt P] with k hh hk hb ht
  have hsmall : ((P.eval k:ℕ):ℝ) * ((2:ℝ)^k)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast ht.le
  have h := mul_le_mul_of_nonneg_left (rate_le H hk hb) (Nat.cast_nonneg (α := ℝ) (P.eval k))
  linarith

end FormalProof4FHE.LWE.GSWOneCircular.Mixed.Normal
