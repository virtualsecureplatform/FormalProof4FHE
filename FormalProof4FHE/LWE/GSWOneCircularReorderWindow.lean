import FormalProof4FHE.LWE.GSWOneCircularReorderReach

/-! # The surviving interactions lie within any chosen block -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Extrapolate BinaryGuessCheck
open Matrix Recycle Restriction GSWSelfKey GSWSampling Prediction GSWStoredSecurityView
  GSWMixedStoredView GSWQuadraticPreimage Direct.Complement

open Interaction

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

theorem restrict_coeff {n m : ℕ} (e : Fin m ↪ Fin n) (f : Groups n → ℝ) (U : Groups m) :
    Interaction.coeff (fun S ↦ f (S.map e)) U = Interaction.coeff f (U.map e) := by
  rw [← one_mul (Interaction.coeff _ U)]
  refine Internal.Shuffle.unique _ (fun S ↦ Interaction.coeff f (S.map e)) _ ?_ _
  intro R
  rw [one_mul,Interaction.expand f]
  simp only [monomialAt,mul_ite,mul_one,mul_zero,← Finset.sum_filter]
  have h {j : ℕ} (T : Groups j) : Finset.univ.filter (fun A ↦ A ⊆ T) = T.powerset := by
    ext
    simp
  rw [h,h]
  have he : R.powerset.map (Finset.mapEmbedding e).toEmbedding = (R.map e).powerset := by
    apply Finset.eq_of_subset_of_card_le
    · intro A hA
      obtain ⟨B,hB,rfl⟩ := Finset.mem_map.mp hA
      exact Finset.mem_powerset.mpr (Finset.map_subset_map.mpr (Finset.mem_powerset.mp hB))
    · simp
  rw [← he,Finset.sum_map]
  rfl

structure WindowAt (k : ℕ) where
  u : ℕ
  fits : u ≤ k+1
  embed : Fin (spanSize k u) ↪ Fin (dimension k)
  y : Bits (dimension k)

noncomputable def localSum (k : ℕ) (D : ViewObserver k) (W : WindowAt k)
    (s : Bits (dimension k)) :=
  ∑ U ∈ Finset.univ.filter (fun U : Groups (spanSize k W.u) ↦ reach W.u < U.card),
    Interaction.coeff (table k D W.y s) (U.map W.embed) *
      discrepancyAt W.u (monomialAt U)

theorem local_eq (k : ℕ) (D : ViewObserver k) (W : WindowAt k) (s : Bits (dimension k)) :
    localSum k D W s = remainder W.u (window k W.u W.embed D W.y s) := by
  unfold localSum remainder window
  exact Finset.sum_congr rfl fun U _ ↦ congrArg (· * _) (restrict_coeff _ _ _).symm

variable (D : ∀ k, ViewObserver k) (W : ∀ k, WindowAt k)

theorem window_error {P : Polynomial ℕ} (hd : Small D P) (hl : Hard cubic)
    (hw : ∀ᶠ k in Filter.atTop, 2 ≤ (W k).u) :
    negligible (fun k ↦ ENNReal.ofReal
      (𝔼 s, |matched D k s - localSum k (D k) (W k) s|)) := by
  obtain ⟨b,hb,hu⟩ := every_window P hl
  refine negligible_of_eventuallyLE ?_ hb
  filter_upwards [hw] with k hk
  apply ENNReal.ofReal_le_ofReal
  have h0 (s y : Bits (dimension k)) : Interaction.replace ∅ s y = s := by
    funext j
    simp [Interaction.replace]
  simp only [local_eq]
  simpa only [table,matched,h0] using
    hu k _ hk (W k).fits (W k).embed (D k) (hd k) (W k).y

theorem window_iff {P : Polynomial ℕ} (hd : Small D P) (hl : Hard cubic)
    (hw : ∀ᶠ k in Filter.atTop, 2 ≤ (W k).u) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |𝔼 s, localSum k (D k) (W k) s|) := by
  have h (k : ℕ) : advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k) =
      |𝔼 s, matched D k s| := by rw [← signed_matched]; rfl
  simp_rw [h]
  apply Internal.Shuffle.transfer
  refine negligible_of_le ?_ (window_error D W hd hl hw)
  intro k
  rw [← Finset.expect_sub_distrib]
  exact ENNReal.ofReal_le_ofReal (Finset.abs_expect_le _ _)

theorem secure_of_local_cancellation {P : Polynomial ℕ} (hd : Small D P) (hl : Hard cubic)
    (hw : ∀ᶠ k in Filter.atTop, 2 ≤ (W k).u)
    (hc : ∀ᶠ k in Filter.atTop, ∀ U : Groups (spanSize k (W k).u), reach (W k).u < U.card →
      (𝔼 s, Interaction.coeff (table k (D k) (W k).y s) (U.map (W k).embed)) = 0) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) := by
  apply (window_iff D W hd hl hw).mpr
  refine negligible_of_eventuallyLE ?_ DiscreteGaussianTail.half_pow_negligible
  filter_upwards [hc] with k hk
  have hz : (𝔼 s, localSum k (D k) (W k) s) = 0 := by
    unfold localSum
    rw [Finset.expect_sum_comm]
    refine Finset.sum_eq_zero fun U hu ↦ ?_
    rw [← Finset.expect_mul,hk U (Finset.mem_filter.mp hu).2,zero_mul]
  simp [hz]

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
