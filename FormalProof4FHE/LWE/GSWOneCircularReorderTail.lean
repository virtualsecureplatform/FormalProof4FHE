import FormalProof4FHE.LWE.GSWOneCircularReorderProfile

/-! # High order interactions after choosing the replacement string from a list -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Extrapolate BinaryGuessCheck
open Matrix Recycle Restriction GSWSelfKey GSWSampling Prediction GSWStoredSecurityView
  GSWMixedStoredView GSWQuadraticPreimage Direct.Complement

open Interaction

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable (N : Polynomial ℕ)

structure Baselines (k : ℕ) where
  entries : Fin (N.eval k) → Bits (dimension k)
  pick : Bits (dimension k) → Fin (N.eval k)

variable {N} (D : ∀ k, ViewObserver k) (Y : ∀ k, Baselines N k)

noncomputable def tailAt (k : ℕ) (s : Bits (dimension k)) :=
  upper k (D k) ((Y k).entries ((Y k).pick s)) s

noncomputable def matched (k : ℕ) (s : Bits (dimension k)) :=
  effect (fresh k) (native k) (publicSamples k) (D k) s s

theorem conditional_tail {P : Polynomial ℕ} (hd : Small D P) (hl : Hard cubic) :
    negligible (fun k ↦ ENNReal.ofReal (𝔼 s, |matched D k s - tailAt D Y k s|)) := by
  obtain ⟨b,hb,hu⟩ := uniform_upper P hl
  refine negligible_of_le ?_ (negligible_polynomial_mul hb N)
  intro k
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  let f := fun (s : Bits (dimension k)) (i : Fin (N.eval k)) ↦
    |matched D k s - upper k (D k) ((Y k).entries i) s|
  refine le_trans (b := 𝔼 s, ∑ i, f s i) (Finset.expect_le_expect fun s _ ↦
    Finset.single_le_sum (f := f s) (fun i _ ↦ abs_nonneg _) (Finset.mem_univ ((Y k).pick s))) ?_
  rw [Finset.expect_sum_comm]
  refine le_trans (b := ∑ _i : Fin (N.eval k), b k)
    (Finset.sum_le_sum fun i _ ↦ ?_) (by simp [nsmul_eq_mul])
  have he (s y : Bits (dimension k)) : Interaction.replace ∅ s y = s := by
    funext j
    simp [Interaction.replace]
  simpa only [table,he,matched,f] using
    hu k (D k) (hd k) ((Y k).entries i)

theorem signed_matched (k : ℕ) :
    score (real (native k) (dimension k) (publicSamples k) (fresh k)) (D k) -
      score (zero (native k) (dimension k) (publicSamples k) (fresh k)) (D k) =
      𝔼 s, matched D k s := by
  rw [Summary.gap_eq (fresh k) (native k) (publicSamples k) (D k) (Prefix.splitAt (fits k))]
  simp only [PairOrder.response, Block.extend_one,matched,Equiv.Perm.coe_one,Function.comp_id]

theorem tail_iff {P : Polynomial ℕ} (hd : Small D P) (hl : Hard cubic) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |𝔼 s, tailAt D Y k s|) := by
  have h (k : ℕ) : advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k) =
      |𝔼 s, matched D k s| := by rw [← signed_matched]; rfl
  simp_rw [h]
  apply Internal.Shuffle.transfer
  refine negligible_of_le ?_ (conditional_tail D Y hd hl)
  intro k
  rw [← Finset.expect_sub_distrib]
  exact ENNReal.ofReal_le_ofReal (Finset.abs_expect_le _ _)

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
