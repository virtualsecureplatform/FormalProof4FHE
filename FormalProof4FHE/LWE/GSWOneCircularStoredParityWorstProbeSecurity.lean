import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstMaskStability

/-! # Recovery with adaptive linear measurements and full public masks -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public (swap)


variable (k : ℕ) {T : Type} (read : Batch k → T)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "fixedKey" => fixedRealView (p := publicSamples k) (native k)



open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)
open IntervalCover.Circuit.Gates (samples samples_eval)


variable {r : ℕ} (W : T → Plan k r) (f : Guess k)

theorem failures_bound [Fintype T] (hm : measured k read W) (hr : r+k ≤ N) :
    hitRate k read (failures k W) ≤
      ((samples.eval k : ℕ) : ℝ) * (1/2:ℝ)^k + ((samples.eval k : ℕ) : ℝ) * (1/2:ℝ)^k := by
  have h := hit_bound k read (failures k W) _ _ (measured_card k read W hm)
    (fun t ↦ bad_count k (W t))
  have hh : (((M * 2^r : ℕ) : ℝ) / 2^N) ≤ ((samples.eval k : ℕ) : ℝ) * (1/2:ℝ)^k := by
    simpa using (ratio k (b := 0) hr)
  rw [add_div] at h
  exact h.trans (add_le_add hh hh)

variable {U : ℕ → Type} [∀ j, Fintype (U j)] (d : ℕ → ℕ)
    (obs : ∀ j, Batch j → U j) (G : ∀ j, U j → Plan j (d j))
    (hr : ∀ᶠ j in Filter.atTop, d j + j ≤ dimension j)
    (hm : ∀ j, measured j (obs j) (G j))

include hr hm in
theorem failures_negligible :
    negligible (fun j ↦ ENNReal.ofReal (hitRate j (obs j) (failures j (G j)))) := by
  have hp := scaled samples DiscreteGaussianTail.half_pow_negligible
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hp hp)
  filter_upwards [hr] with j hj
  exact ENNReal.ofReal_le_ofReal (failures_bound j _ _ (hm j) hj)

include hr hm in
theorem remove_stable (hl : Hard dimension) (P : Polynomial ℕ) (F : ∀ j, Guess j)
    (hf : ∀ j, Fits j (F j) (P.eval j))
    (hc : negligible (fun j ↦ ENNReal.ofReal (changed j (obs j) (G j) (F j)))) :
    negligible (fun j ↦ ENNReal.ofReal (wins j (F j))) := by
  obtain ⟨ε,he,hu⟩ := Correction.Affine.uniform_affine F (P := P) hl hf
  refine negligible_of_le ?_ (negligible_ofReal_add (negligible_ofReal_add hc he)
    (failures_negligible d obs G hr hm))
  intro j
  exact ENNReal.ofReal_le_ofReal ((change_bounds j _ _ _ (hm j)).2.trans
    (add_le_add (add_le_add le_rfl (hu j _)) le_rfl))

include hr hm in
theorem circular_iff_changed (hl : Hard dimension) :
    Circular ↔ ∀ (P : Polynomial ℕ) (F : ∀ j, Guess j), (∀ j, Fits j (F j) (P.eval j)) →
      negligible (fun j ↦ ENNReal.ofReal (changed j (obs j) (G j) (F j))) := by
  rw [circular_iff_oneWay hl]
  constructor
  · intro h P F hf
    exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (change_bounds j _ _ _ (hm j)).1)
      (h P F hf)
  intro h P F hf
  exact remove_stable d obs G hr hm hl P F hf (h P F hf)

/-- Invariance is needed only for changes at nonzero quadratic columns. -/
def usesProbes : Prop :=
  ∀ (s : Secret k) (X : Batch k) (Z : Table k),
    invisible k (W (read X)) Z → (∀ j, Correction.Affine.cross k s j = 0 → ∀ i, Z i j = 0) →
    f (save (X.1+Z,X.2)) = f (save X)

theorem no_change (h : usesProbes k read W f) : changed k read W f = 0 := by
  unfold changed
  have hh (s : Secret k) (X : Batch k) (hf : f (save X) = s) : stable k read W f s X :=
    fun Z hz _ h0 ↦ (h s X Z hz h0).trans hf
  have he (s : Secret k) (X : Batch k) :
      ¬(f (save X) = s ∧ ¬stable k read W f s X ∧ s ∉ failures k W (read X)) :=
    fun hc ↦ hc.2.1 (hh s X hc.1)
  simp only [ite_eq_right (he _ _),expectation_const]

include hr hm in
theorem probes_secure (hl : Hard dimension) (P : Polynomial ℕ) (F : ∀ j, Guess j)
    (hf : ∀ j, Fits j (F j) (P.eval j))
    (h : ∀ j, usesProbes j (obs j) (G j) (F j)) :
    negligible (fun j ↦ ENNReal.ofReal (wins j (F j))) := by
  apply remove_stable d obs G hr hm hl P F hf
  simp_rw [no_change _ _ _ _ (h _),ENNReal.ofReal_zero]
  exact negligible_zero


def publicTable (X : Batch k) (i : Fin N) (j : Fin (publicSamples k)) :=
  X.1 i (publicColumn (native k) j)

theorem uses_public (h : measured k read W)
    (hf : ∀ X Y : Batch k, read X = read Y → X.2 = Y.2 → publicTable k X = publicTable k Y →
      f (save X) = f (save Y)) : usesProbes k read W f := by
  intro s X Z hz h0
  apply hf
  · exact (h _ Z hz X.1 X.2).mpr rfl
  · rfl
  funext i j
  have hc : Correction.Affine.cross k s (publicColumn (native k) j) = 0 := by
    simp [Correction.Affine.cross,Layout.cross,publicColumn]
  exact add_eq_left.mpr (h0 _ hc i)

include hr hm in
theorem measured_statistical (test : ∀ j, Secret j → U j → Prop) :
    negligible (fun j ↦ ENNReal.ofReal (gap j (obs j) (test j))) := by
  refine negligible_of_eventuallyLE ?_ (scaled samples DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [hr] with j hj
  apply ENNReal.ofReal_le_ofReal
  refine (statistical j _ _ _ (measured_card j _ _ (hm j))).trans ?_
  simpa using (ratio j (b := 0) hj)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure
