import FormalProof4FHE.LWE.GSWOneCircularMaskTransportRectangleCharacters

/-! # A simultaneous growing cutoff in the two Walsh spectra of the original observer -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle.Grid
open Prediction Parity Interaction GSWSampling GSWSelfKey Tangent Tangent.Clique
  Extrapolate Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {n m d : ℕ} (fit : d * (m*m) ≤ n)
local notation "B" => Bits n

noncomputable def atSecret (s : B) (f : B → B → ℝ) (w : B × B) :=
  (transform f w * walsh w.1 s) * walsh w.2 s

theorem average (S T : Groups m) (s : B) (f : B → B → ℝ) :
    (𝔼 u, 𝔼 v, f (replace (strip fit true S) s u) (replace (strip fit false T) s v)) =
      ∑ w : B × B, (atSecret s f w * Sides.avoid (touched fit true w.1) S) *
        Sides.avoid (touched fit false w.2) T := by
  conv_lhs => enter [2,u,2,v]; rw [inverse f]
  simp only [Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [← Finset.mul_expect, ← Finset.expect_mul, average_character,atSecret]
  ring

variable {q : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
  (χ : ProbComp (ZMod q)) (D : Observer g n p)
local notation "M" => errorCount g n p

noncomputable def response (s u v : B) :=
  score (Twin.fixed χ M s) (translated g p D u v) -
    score (Twin.fixed χ M s) (liftObserver g n p D)

noncomputable def amplitude (w : B × B) :=
  𝔼 s, atSecret s (response g p χ D s) w

theorem spectrum (S T : Groups m) :
    surface fit g p χ D S T =
      ∑ w : B × B, (amplitude g p χ D w * Sides.avoid (touched fit true w.1) S) *
        Sides.avoid (touched fit false w.2) T := by
  simp only [amplitude, Finset.expect_mul, ← Finset.expect_sum_comm]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  rw [← average fit S T s (response g p χ D s),control,Direct.Square.mix_score,
    ← Finset.univ_product_univ,Finset.expect_product]
  simp only [response,Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty]

noncomputable def tailSum (r : ℕ) :=
  ∑ w ∈ Finset.univ.filter (fun w : B × B ↦
      r ≤ (touched fit true w.1).card ∧ r ≤ (touched fit false w.2).card),
    amplitude g p χ D w * Sides.multiplier 1 r (touched fit false w.2) *
      Sides.multiplier 1 r (touched fit true w.1)

theorem spectrum_eq (r : ℕ) (hr : r^2 ≤ m) :
    high r (surface fit g p χ D) = tailSum fit g p χ D r := by
  rw [← high_eq _ _ hr]
  exact Sides.general_survivors 1 r _ (amplitude g p χ D)
    (fun w ↦ touched fit true w.1) (fun w ↦ touched fit false w.2)
    (spectrum fit g p χ D) (by simpa using hr)

theorem circular_iff_walsh (O : ∀ k, ViewObserver k)
    (hc : negligible (fun k ↦ ENNReal.ofReal (Prefix.narrowCost (trial O) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (O k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |tailSum (fits_cells k) (native k)
      (publicSamples k) (fresh k) (O k) (Nat.sqrt (scale k))|) := by
  rw [circular_iff O hc]
  simp only [remainder,abs_neg,spectrum_eq _ _ _ _ _ _ (Nat.sqrt_le' _)]

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle.Grid
