import FormalProof4FHE.LWE.GSWOneCircularReorderAccelerated

/-! # The signed high order remainder in the full stored-key game -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Extrapolate BinaryGuessCheck
open Matrix Recycle Restriction GSWSelfKey GSWSampling Prediction GSWStoredSecurityView
  GSWMixedStoredView GSWQuadraticPreimage Direct.Complement

open Interaction

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {N : Polynomial ℕ} (D : ∀ k, ViewObserver k) (Y : ∀ k, Baselines N k)

noncomputable def beyond (k : ℕ) (s : Bits (dimension k)) :=
  remainder (k+1) (table k (D k) ((Y k).entries ((Y k).pick s)) s)

theorem conditional_remainder {P : Polynomial ℕ} (hd : Small D P) (hl : Hard cubic) :
    negligible (fun k ↦ ENNReal.ofReal (𝔼 s, |matched D k s - beyond D Y k s|)) := by
  obtain ⟨b,hb,hu⟩ := accelerated P hl
  refine negligible_of_eventuallyLE ?_ (negligible_polynomial_mul hb N)
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  let f := fun (s : Bits (dimension k)) (i : Fin (N.eval k)) ↦
    |matched D k s - remainder (k+1) (table k (D k) ((Y k).entries i) s)|
  refine le_trans (b := 𝔼 s, ∑ i, f s i) (Finset.expect_le_expect fun s _ ↦
    Finset.single_le_sum (f := f s) (fun i _ ↦ abs_nonneg _) (Finset.mem_univ ((Y k).pick s))) ?_
  rw [Finset.expect_sum_comm]
  refine le_trans (b := ∑ _i : Fin (N.eval k), b k)
    (Finset.sum_le_sum fun i _ ↦ ?_) (by simp [nsmul_eq_mul])
  have he (s y : Bits (dimension k)) : Interaction.replace ∅ s y = s := by
    funext j
    simp [Interaction.replace]
  simpa only [table,he,matched,f] using
    hu k hk (D k) (hd k) ((Y k).entries i)

theorem remainder_iff {P : Polynomial ℕ} (hd : Small D P) (hl : Hard cubic) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |𝔼 s, beyond D Y k s|) := by
  have h (k : ℕ) : advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k) =
      |𝔼 s, matched D k s| := by rw [← signed_matched]; rfl
  simp_rw [h]
  apply Internal.Shuffle.transfer
  refine negligible_of_le ?_ (conditional_remainder D Y hd hl)
  intro k
  rw [← Finset.expect_sub_distrib]
  exact ENNReal.ofReal_le_ofReal (Finset.abs_expect_le _ _)

theorem of_vanishing_interactions {P : Polynomial ℕ} (hd : Small D P) (hl : Hard cubic)
    (hg : ∀ᶠ k in Filter.atTop, ∀ s,
      Low (reach (k+1)) (table k (D k) ((Y k).entries ((Y k).pick s)) s)) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) := by
  apply (remainder_iff D Y hd hl).mpr
  refine negligible_of_eventuallyLE ?_ DiscreteGaussianTail.half_pow_negligible
  filter_upwards [hg] with k hk
  have hz (s : Bits (dimension k)) : beyond D Y k s = 0 := by
    unfold beyond remainder
    refine Finset.sum_eq_zero fun U hu ↦ ?_
    rw [hk s U (Finset.mem_filter.mp hu).2,zero_mul]
  simp [hz]

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
