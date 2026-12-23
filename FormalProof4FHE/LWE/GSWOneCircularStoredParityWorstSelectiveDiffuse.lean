import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveTail

/-! # Reduction to dispersed correct answers on the remaining controls -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Triangle.FreeMask.Extract (size)
open Correction.Affine (Secret Body)
open IntervalCover.Circuit.Gates (samples)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

theorem amplified (k : ℕ) {U : Type} [Fintype U] {r u h : ℕ} (hu : Fintype.card U ≤ 2^u)
    (hr : scale k ^ 5 + (h+u) + r + k ≤ dimension k) :
    2^h * ((Fintype.card ((Fin (size k) → ZMod (modulus k)) × U) : ℝ) * limit k r) ≤
      (((samples+1).eval k : ℕ) : ℝ) * (1/2:ℝ)^k := by
  have hc : Fintype.card ((Fin h → Bool) × U) ≤ 2^(h+u) := by
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,pow_add]
    exact Nat.mul_le_mul_left _ hu
  refine le_trans (le_of_eq ?_) (estimate k hc hr)
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_ofNat]
  ring


noncomputable def incidentSlope (k : ℕ) (S : Finset (Fin (dimension k))) :=
  slope k (incident k S) (incident_affine k S).choose
    (fun u ↦ (Affine.genuine k).1 + u.val.1)

theorem incident_bounds (k : ℕ) (S : Finset (Fin (dimension k))) (f : Guess k)
    {T : Type} [Fintype T] (read : Batch k → T) {r : ℕ} (W : T → Plan k r)
    (hp : partialRead k (incident k S) read W)
    (h : ℕ) (hr : h + S.card + r + k ≤ scale k ^ 5) :
    let I := incident k S
    let A := incidentSlope k S
    diffuse k I f A read h ≤ adjustedRate k I f A ∧
    adjustedRate k I f A ≤ diffuse k I f A read h +
      (((samples+1).eval k : ℕ) : ℝ) * (1/2:ℝ)^k := by
  have he := diffuse_bounds k (incident k S) f read W hp
    (incident_affine k S).choose (fun u ↦ (Affine.genuine k).1 + u.val.1)
    (fun u ↦ u.val.2) (incident_affine k S).choose_spec h
  refine ⟨he.1,he.2.trans (add_le_add le_rfl (amplified k (u := S.card) ?_ ?_))⟩
  · rw [Fintype.card_coe]
    exact Affine.Digits.BinaryControls.card k S
  have hn : dimension k = 2 * scale k ^ 5 := by
    simp [dimension,RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension,binaryDimension]
  omega

theorem circular_iff_diffuse (hl : Hard size)
    (S : ∀ j, Finset (Fin (dimension j))) (h r : ℕ → ℕ)
    {T : ℕ → Type} [∀ j, Fintype (T j)]
    (obs : ∀ j, Batch j → T j) (G : ∀ j, T j → Plan j (r j))
    (hp : ∀ j, partialRead j (incident j (S j)) (obs j) (G j))
    (hr : ∀ᶠ j in Filter.atTop, h j + (S j).card + r j + j ≤ scale j ^ 5) :
    Circular ↔ ∀ (B : Polynomial ℕ) (F : ∀ j, Guess j), (∀ j, Fits j (F j) (B.eval j)) →
      negligible (fun j ↦ ENNReal.ofReal
        (diffuse j (incident j (S j)) (F j) (incidentSlope j (S j)) (obs j) (h j))) := by
  have hn := Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension
    (r := size) Tangent.Clique.Direct.Reorder.Block.fits hl
  let I := fun j ↦ incident j (S j)
  let A := fun j ↦ incidentSlope j (S j)
  rw [circular_iff_oneWay hn]
  constructor
  · intro hw B F hf
    refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
      (adjust_transfer hl B I F hf A) (hw B F hf))
    filter_upwards [hr] with j hj
    apply ENNReal.ofReal_le_ofReal
    refine (incident_bounds j _ (F j) _ _ (hp j) _ hj).1.trans ?_
    rw [abs_sub_comm]
    exact sub_le_iff_le_add.mp (le_abs_self _)
  intro hd B F hf
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    (adjust_transfer hl B I F hf A) (negligible_ofReal_add (hd B F hf)
      (scaled (samples+1) DiscreteGaussianTail.half_pow_negligible)))
  filter_upwards [hr] with j hj
  apply ENNReal.ofReal_le_ofReal
  exact (sub_le_iff_le_add.mp (le_abs_self _)).trans
    (add_le_add le_rfl (incident_bounds j _ (F j) _ _ (hp j) _ hj).2)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective
