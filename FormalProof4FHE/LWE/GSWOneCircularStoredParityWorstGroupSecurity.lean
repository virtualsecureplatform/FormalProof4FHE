import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstGroups

/-! # Discarding grouped mask predictions from full fresh-key recovery -/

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

variable (L : T → Finset (Secret k)) (f : Guess k)

noncomputable def remaining :=
  expectation ($ᵗ Secret k) fun s ↦ expectation (fixedKey (fresh k) s)
    fun X ↦ if f (save X) = s ∧ s ∉ L (read X) then (1:ℝ) else 0

theorem remove_list :
    remaining k read L f ≤ wins k f ∧ wins k f ≤ remaining k read L f + hitRate k read L := by
  rw [mean_score]
  unfold remaining hitRate
  rw [← expectation_add]
  constructor
  · apply Span.mono_E
    intro s
    rw [score,chance,← RandomCheck.indicator,expectation_map]
    apply Span.mono_E
    intro X
    split_ifs <;> grind
  apply Span.mono_E
  intro s
  rw [score,chance,← RandomCheck.indicator,expectation_map,← expectation_add]
  apply Span.mono_E
  intro X
  split_ifs <;> grind

theorem ratio {r b : ℕ} (hr : r+k ≤ N) :
    (((M * 2^r : ℕ) : ℝ) + ((b * 2^r : ℕ) : ℝ)) / 2^N ≤
      (((samples.eval k : ℕ) : ℝ) + b) * (1/2:ℝ)^k := by
  rw [one_div,inv_pow,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
  have hm : M ≤ samples.eval k := by rw [samples_eval]; omega
  have h : (M * 2^r + b*2^r)*2^k ≤ (samples.eval k + b)*2^N := by
    rw [← add_mul,mul_assoc,← pow_add]
    exact Nat.mul_le_mul (Nat.add_le_add_right hm _) (Nat.pow_le_pow_right (by decide) hr)
  exact_mod_cast h

variable {U : ℕ → Type} [∀ j, Fintype (U j)] (r : ℕ → ℕ)
    (obs : ∀ j, Batch j → U j)
    (G : ∀ j, U j → Fin (count j) → Fin (dimension j) → Fin (r j))
    (pred : ∀ j, U j → Finset (Secret j)) (B : Polynomial ℕ)
    (hr : ∀ᶠ j in Filter.atTop, r j + j ≤ dimension j)
    (hg : ∀ j, grouped j (obs j) (G j))
    (hb : ∀ j t, (pred j t).card ≤ B.eval j * 2^(r j))

include hr hg hb in
theorem grouped_negligible :
    negligible (fun j ↦ ENNReal.ofReal (hitRate j (obs j) (pred j))) := by
  refine negligible_of_eventuallyLE ?_ (scaled (samples+B) DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [hr] with j hj
  rw [Polynomial.eval_add,Nat.cast_add]
  exact ENNReal.ofReal_le_ofReal
    ((grouped_bound j _ _ (hg j) _ _ (hb j)).trans (ratio j hj))

include hr hg hb in
theorem circular_iff_remaining (hl : Hard dimension) :
    Circular ↔ ∀ (P : Polynomial ℕ) (F : ∀ j, Guess j), (∀ j, Fits j (F j) (P.eval j)) →
      negligible (fun j ↦ ENNReal.ofReal (remaining j (obs j) (pred j) (F j))) := by
  rw [circular_iff_oneWay hl]
  constructor
  · intro h P F hf
    exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (remove_list j _ _ _).1)
      (h P F hf)
  intro h P F hf
  exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (remove_list j _ _ _).2)
    (negligible_ofReal_add (h P F hf) (grouped_negligible r obs G pred B hr hg hb))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure
