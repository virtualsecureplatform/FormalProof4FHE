import FormalProof4FHE.LWE.GSWOneCircularCornerVertex

/-! # Binary LWE bounds indexed by a vertex cover of the prescribed pairs -/

open OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Corner
open GSWSampling Security Restriction RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {d l h : ℕ → ℕ} (E : ∀ k, Fin (h k) ⊕ Fin (d k-h k) ≃ Fin (d k))
  (e : ∀ k, Fin (d k) ⊕ Fin (l k) ≃ Fin (dimension k))
  (D : ∀ k, ViewObserver k) (I : ∀ k, List (Triangle.Index (d k)))

def vertexTrial (k : ℕ) := vertexTest (E k) (I k) (e k) (native k) (publicSamples k) (D k)

noncomputable def vertexCost (k : ℕ) := LearningWithErrors.realAdvantage
  (binary (d k) (count k) (narrow k))
  (NoiseFlooding.reduction (fresh k) (vertexTrial E e D I k))

variable (hc : ∀ k, Covers (E k) (I k)) (P : Polynomial ℕ)
  (hp : ∀ᶠ k in Filter.atTop, 2^(d k-h k) ≤ P.eval k)

include hc hp in
theorem vertex_difference
    (hb : negligible (fun k ↦ ENNReal.ofReal (vertexCost E e D I k)))
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k))) :
    negligible (fun k ↦ ENNReal.ofReal |fullGap D k - listGap e D I k|) := by
  have h₁ := wide_negligible (r := d) (vertexTrial E e D I) hb
  have h₂ := wide_negligible (r := dimension)
    (fun k ↦ liftObserver (native k) (dimension k) (publicSamples k) (D k)) hz
  have h₃ : negligible (fun k ↦ ENNReal.ofReal
      (2^(d k-h k) * LearningWithErrors.realAdvantage (binary (d k) (count k) (fresh k))
        (vertexTrial E e D I k))) := by
    refine negligible_of_eventuallyLE ?_ (negligible_polynomial_mul h₁ P)
    filter_upwards [hp] with k hk
    rw [ENNReal.ofReal_mul (by positivity), ← Nat.cast_ofNat (n := 2) (R := ℝ),
      ← Nat.cast_pow, ENNReal.ofReal_natCast]
    exact mul_le_mul_left (Nat.cast_le.mpr hk) _
  refine negligible_of_le ?_ (negligible_ofReal_add h₃ h₂)
  intro k
  exact ENNReal.ofReal_le_ofReal (vertex_bound (E k) (I k) (e k) (native k) (publicSamples k)
    (fresh k) (D k) (hc k))

include hc hp in
theorem circular_iff_vertex
    (hb : negligible (fun k ↦ ENNReal.ofReal (vertexCost E e D I k)))
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (listGap e D I k)) := by
  have h := vertex_difference E e D I hc P hp hb hz
  change negligible (fun k ↦ ENNReal.ofReal (fullGap D k)) ↔ _
  constructor
  · intro hf
    refine negligible_of_le ?_ (negligible_ofReal_add hf h)
    intro k
    exact ENNReal.ofReal_le_ofReal (by linarith [neg_le_abs (fullGap D k - listGap e D I k)])
  · intro hg
    refine negligible_of_le ?_ (negligible_ofReal_add hg h)
    intro k
    exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (fullGap D k - listGap e D I k)])

theorem circular_iff_incident (c : ℕ)
    (hb : negligible (fun k ↦ ENNReal.ofReal (vertexCost
      (fun j ↦ Prefix.splitAt (Slot.width_le c j)) Slot.full D
      (fun j ↦ incidentList (dimension j) (Slot.width c j)) k)))
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (listGap Slot.full D
      (fun j ↦ incidentList (dimension j) (Slot.width c j)) k)) :=
  circular_iff_vertex _ _ _ _ (fun j ↦ covered (Slot.width_le c j))
    ((Polynomial.X + 1)^c) (Filter.Eventually.of_forall (Slot.polynomial c)) hb hz

end FormalProof4FHE.LWE.GSWOneCircular.Corner
