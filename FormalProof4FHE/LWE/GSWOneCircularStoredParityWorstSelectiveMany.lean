import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveHarvest
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFrequent

/-! # Reduction to simultaneous recovery on the remaining controls -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Triangle.FreeMask.Extract (size)
open Correction.Affine (Secret Body)
open IntervalCover.Circuit.Gates (samples)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled eventually_small)

open Filter

noncomputable def many (k : ℕ) (f : Guess k) (S : Finset (Fin (dimension k))) (h : ℕ) (ε : ℝ) :=
  harvest k (incident k S) f (incident_affine k S).choose
    (fun u ↦ (Affine.genuine k).1 + u.val.1) (fun u ↦ u.val.2) ε (2^h)

theorem many_bounds (k : ℕ) (f : Guess k) (S : Finset (Fin (dimension k))) (h : ℕ)
    (hr : S.card + h + k ≤ scale k ^ 5) (ε : ℝ) (he : 0 ≤ ε) :
    ε * many k f S h ε ≤ adjustedRate k (incident k S) f (incidentSlope k S) ∧
    adjustedRate k (incident k S) f (incidentSlope k S) ≤ many k f S h ε + ε + (1/2:ℝ)^k := by
  have hb := harvest_bounds k (incident k S) f (incident_affine k S).choose
    (fun u ↦ (Affine.genuine k).1 + u.val.1) (fun u ↦ u.val.2)
    (incident_affine k S).choose_spec ε he (2^h)
  refine ⟨hb.1,hb.2.trans (add_le_add le_rfl (penalty k ?_ hr))⟩
  rw [Fintype.card_coe]
  exact Affine.Digits.BinaryControls.card k S

attribute [local irreducible] score in
theorem circular_iff_many (hl : Hard size)
    (S : ∀ j, Finset (Fin (dimension j))) (h : ℕ → ℕ)
    (hr : ∀ᶠ j in atTop, (S j).card + h j + j ≤ scale j ^ 5) :
    Circular ↔ ∀ (B : Polynomial ℕ) (F : ∀ j, Guess j), (∀ j, Fits j (F j) (B.eval j)) →
      ∀ d : ℕ, negligible (fun j ↦ ENNReal.ofReal
        (many j (F j) (S j) (h j) (1/(2*((j:ℝ)+1)^d)))) := by
  have hn := Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension
    (r := size) Tangent.Clique.Direct.Reorder.Block.fits hl
  let I := fun j ↦ incident j (S j)
  let A := fun j ↦ incidentSlope j (S j)
  rw [circular_iff_oneWay hn]
  constructor
  · intro hw B F hf d
    refine negligible_of_eventuallyLE ?_ (scaled (2*(Polynomial.X+1)^d)
      (negligible_ofReal_add (adjust_transfer hl B I F hf A) (hw B F hf)))
    filter_upwards [hr] with j hj
    apply ENNReal.ofReal_le_ofReal
    simp only [Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_add,
      Polynomial.eval_X,Polynomial.eval_one,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,
      Nat.cast_add,Nat.cast_one]
    have hb := (many_bounds j (F j) (S j) (h j) hj (1/(2*((j:ℝ)+1)^d)) (by positivity)).1
    rw [one_div,inv_mul_le_iff₀ (by positivity)] at hb
    rw [one_div]
    apply le_trans hb
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [abs_sub_comm]
    exact sub_le_iff_le_add.mp (le_abs_self _)
  intro hd
  by_contra hno
  obtain ⟨B,F,d,hf,hu⟩ := universal_of_failure hno
  have hs := eventually_small (scaled (2*(Polynomial.X+1)^d)
    (negligible_ofReal_add (adjust_transfer hl B I F hf A)
      (negligible_ofReal_add (hd B F hf d) DiscreteGaussianTail.half_pow_negligible)))
  obtain ⟨j,hj,ht,hrj⟩ := (hu.and_eventually (hs.and hr)).exists
  simp only [Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_add,
    Polynomial.eval_X,Polynomial.eval_one,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,
    Nat.cast_add,Nat.cast_one] at ht
  have hw : 1 / ((j:ℝ)+1)^d ≤ wins j (F j) := by
    rw [mean_score]
    conv_lhs => rw [← expectation_const ($ᵗ Secret j) (1/((j:ℝ)+1)^d)]
    apply Span.mono_E
    intro s
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact (hj s).le
  have hb := (many_bounds j (F j) (S j) (h j) hrj (1/(2*((j:ℝ)+1)^d)) (by positivity)).2
  have hw' := hw.trans ((sub_le_iff_le_add.mp (le_abs_self _)).trans (add_le_add le_rfl hb))
  rw [mul_comm,← lt_div_iff₀ (by positivity)] at ht
  have hid : 1/((j:ℝ)+1)^d = 1/(2*((j:ℝ)+1)^d) + 1/(2*((j:ℝ)+1)^d) := by
    field_simp
    ring
  unfold I A at ht
  linarith only [hw',ht,hid]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective
