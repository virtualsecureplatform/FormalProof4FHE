import FormalProof4FHE.LWE.GSWOneCircularReorderOscillation

/-! # One estimate across every admissible block size and replacement string -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Extrapolate BinaryGuessCheck
open Matrix Recycle Restriction GSWSelfKey GSWSampling Prediction GSWStoredSecurityView
  GSWMixedStoredView GSWQuadraticPreimage Direct.Complement

open Interaction

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

open Filter
open scoped Topology

def calm (k : ℕ) (D : ViewObserver k) : Prop :=
  ∃ u, logWidth k ≤ u ∧ u ≤ k+1 ∧ ∃ y : Bits (dimension k),
    light (responseTable k D y) u (spanSize k u)

theorem oscillation_security {P : Polynomial ℕ} (D : ∀ k, ViewObserver k)
    (hd : Small D P) (hl : Hard cubic) :
    ∃ ε : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (ε k)) ∧
      ∀ k ≥ 3, calm k (D k) →
        advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k) ≤ ε k := by
  obtain ⟨b,hb,hu⟩ := uniform_columns P hl
  have hsmall : negligible (fun k ↦ ENNReal.ofReal ((1/2)^cubic k)) := by
    refine negligible_of_le ?_ DiscreteGaussianTail.half_pow_negligible
    intro k
    have hc : k ≤ cubic k := (Nat.le_succ k).trans (Nat.le_self_pow (by decide) _)
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one (by norm_num) (by norm_num) hc)
  let Q : Polynomial ℕ := (Flip.Original.size+1)^2
  let R : Polynomial ℕ := (Polynomial.X+1)^8
  let loss := fun k ↦ ((Q.eval k:ℕ):ℝ) * (((R.eval k:ℕ):ℝ) * (b k + (1/2:ℝ)^cubic k) +
    ((((Flip.Original.size+1)*R).eval k:ℕ):ℝ) * (1/2)^reach (logWidth k))
  have hmul (L : Polynomial ℕ) {v : ℕ → ℝ}
      (hv : negligible (fun k ↦ ENNReal.ofReal (v k))) :
      negligible (fun k ↦ ENNReal.ofReal (((L.eval k:ℕ):ℝ) * v k)) := by
    refine negligible_of_le ?_ (negligible_polynomial_mul hv L)
    intro k
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
  refine ⟨loss,hmul Q (negligible_ofReal_add (hmul R (negligible_ofReal_add hb hsmall))
    (hmul _ log_decay)),?_⟩
  rintro k hk ⟨u,hlo,hhi,y,hy⟩
  have hs : 3 ≤ logWidth k := Nat.succ_le_succ
    (Nat.le_log_of_pow_le (by decide) (by norm_num; omega))
  have hb0 := (Finset.expect_nonneg fun s _ ↦ abs_nonneg _).trans
    (hu k (D k) (hd k) y Finset.univ (by simpa using fits k))
  have hf (S : Groups (dimension k)) : |responseTable k (D k) y S| ≤ 1 :=
    (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun s _ ↦
      table_bounded k (D k) y s S)
  have ht (S : Groups (dimension k)) (hs' : cubic k ≤ S.card) :
      |responseTable k (D k) y S| ≤ b k :=
    (Finset.abs_expect_le _ _).trans (hu k (D k) (hd k) y S hs')
  rw [response_eq D k y]
  have hm : spanSize k u ≤ dimension k := by
    rw [full_span]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hhi _)
  refine (oscillation_bound _ _ (hs.trans hlo) hm hf hb0 ht hy).trans ?_
  simp only [loss,Q,R,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_X,
    Polynomial.eval_pow,Polynomial.eval_one,Flip.Original.size_eq,
    Nat.cast_mul,Nat.cast_pow]
  have hr : reach (logWidth k) ≤ reach u :=
    Nat.mul_le_mul hlo (Nat.log_mono_right hlo)
  have he := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hr
  rw [Nat.cast_add (dimension k),Nat.cast_one]
  gcongr
  simp [dimension,RecursiveFeatureBootstrapParameters.dimension,
    RecursiveFeaturePublicKeyParameters.dimension]

theorem secure_of_calm {P : Polynomial ℕ} (D : ∀ k, ViewObserver k)
    (hd : Small D P) (hl : Hard cubic) (hc : ∀ᶠ k in atTop, calm k (D k)) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) := by
  obtain ⟨ε,hε,h⟩ := oscillation_security D hd hl
  refine negligible_of_eventuallyLE ?_ hε
  filter_upwards [eventually_ge_atTop 3,hc] with k hk h' using
    ENNReal.ofReal_le_ofReal (h k hk h')

theorem necessary_oscillation {P : Polynomial ℕ} (D : ∀ k, ViewObserver k)
    (hd : Small D P) (hl : Hard cubic)
    (h : ¬ negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k)))) :
    ∃ᶠ k in atTop, ∀ u, logWidth k ≤ u → u ≤ k+1 → ∀ y : Bits (dimension k),
      ∃ R : Finset ℕ, Alternates (oriented (responseTable k (D k) y) u) R ∧
        1/4 < ∑ i ∈ R, charge i ∧ ∀ j ∈ R, reach u < j ∧ j ≤ spanSize k u ∧
          threshold (dimension k) (spanSize k u) j < |Color.total (responseTable k (D k) y) j| := by
  have hf : ∃ᶠ k in atTop, ¬ calm k (D k) := by
    unfold Filter.Frequently
    simp only [not_not]
    exact fun he ↦ h (secure_of_calm D hd hl he)
  refine hf.mono fun k hk u hlo hhi y ↦ ?_
  have hn : ¬ light (responseTable k (D k) y) u (spanSize k u) :=
    fun he ↦ hk ⟨u,hlo,hhi,y,he⟩
  unfold light at hn
  push Not at hn
  obtain ⟨R,hR,ha,hc⟩ := hn
  have hm : spanSize k u ≤ dimension k := by
    rw [full_span]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hhi _)
  exact ⟨R,ha,hc,fun j hj ↦ exceptional_large _ hm (hR hj)⟩

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
