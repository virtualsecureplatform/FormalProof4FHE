import FormalProof4FHE.LWE.GSWOneCircularReorderTail

/-! # A sufficient approximation condition on secret-indexed message tables -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Extrapolate BinaryGuessCheck
open Matrix Recycle Restriction GSWSelfKey GSWSampling Prediction GSWStoredSecurityView
  GSWMixedStoredView GSWQuadraticPreimage Direct.Complement

open Interaction

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

def Low {n : ℕ} (k : ℕ) (G : Groups n → ℝ) :=
  ∀ U : Groups n, k < U.card → Interaction.coeff G U = 0

theorem low_zero {n : ℕ} (k d : ℕ) (G : Groups n → ℝ) (hg : Low k G) :
    upperPart d (k+1) G = 0 := by
  have hz (S : Groups n) : Interaction.high (k+1) G S = 0 := by
    refine Finset.sum_eq_zero fun U hu ↦ ?_
    rw [hg U (Finset.mem_filter.mp hu).2,zero_mul]
  simp [upperPart,Extrapolate.difference,mean,hz]

theorem approximate {α : Type} [Fintype α] [Nonempty α] {n d k : ℕ}
    (hn : d*(k+1)^2 ≤ n) (F G : α → Groups n → ℝ)
    (hg : ∀ a, Low k (G a)) (b η : ℝ)
    (hb : ∀ S : Groups n, d ≤ S.card → (𝔼 a, |F a S|) ≤ b)
    (he : ∀ S : Groups n, (𝔼 a, |F a S - G a S|) ≤ η) :
    (𝔼 a, |F a ∅|) ≤ η + 2 * ((k+1 : ℕ) : ℝ) * (η+b) := by
  have ht (S : Groups n) (hs : d ≤ S.card) : (𝔼 a, |G a S|) ≤ η+b := by
    refine le_trans ?_ (add_le_add (he S) (hb S hs))
    rw [← Finset.expect_add_distrib]
    exact Finset.expect_le_expect fun a _ ↦ by
      rw [abs_sub_comm]
      simpa only [sub_zero] using abs_sub_le (G a S) (F a S) 0
  have h := upper_l1 G hn _ ht
  have hz (a : α) := low_zero k d (G a) (hg a)
  simp only [hz,sub_zero] at h
  refine le_trans ?_ (add_le_add (he ∅) h)
  rw [← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun a _ ↦ by
    simpa only [sub_zero] using abs_sub_le (F a ∅) (G a ∅) 0

theorem secure_of_approximation {P : Polynomial ℕ} (D : ∀ k, ViewObserver k)
    (hd : Small D P) (hl : Hard cubic) (y : ∀ k, Bits (dimension k))
    (G : ∀ k, Bits (dimension k) → Groups (dimension k) → ℝ)
    (hg : ∀ k s, Low k (G k s)) (η : ℕ → ℝ)
    (hη : negligible (fun k ↦ ENNReal.ofReal (η k)))
    (he : ∀ k S, (𝔼 s, |table k (D k) (y k) s S - G k s S|) ≤ η k) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) := by
  obtain ⟨b,hb,hu⟩ := uniform_columns P hl
  refine negligible_of_le ?_ (negligible_ofReal_add hη
    (show negligible (fun k ↦ ENNReal.ofReal (2 * ((k+1 : ℕ) : ℝ) * (η k+b k))) from ?_))
  · intro k
    apply ENNReal.ofReal_le_ofReal
    have h0 (s : Bits (dimension k)) :
        Interaction.replace ∅ s (y k) = s := by funext i; simp [Interaction.replace]
    have h := approximate (room k) (table k (D k) (y k)) (G k) (hg k)
      (b k) (η k) (hu k (D k) (hd k) (y k)) (he k)
    simp only [table,h0] at h
    change |score (real (native k) (dimension k) (publicSamples k) (fresh k)) (D k) -
      score (zero (native k) (dimension k) (publicSamples k) (fresh k)) (D k)| ≤ _
    rw [signed_matched D k]
    exact (Finset.abs_expect_le _ _).trans h
  · refine negligible_of_le ?_ (negligible_polynomial_mul (negligible_ofReal_add hη hb)
      (2 * (Polynomial.X + 1)))
    intro k
    rw [Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_add,
      Polynomial.eval_X,Polynomial.eval_one,← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _),Nat.cast_mul,Nat.cast_ofNat]

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
