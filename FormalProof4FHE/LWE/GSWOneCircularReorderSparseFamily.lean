import FormalProof4FHE.LWE.GSWOneCircularReorderSparse

/-! # Sparse exceptional orders in the genuine stored-key experiment -/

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

theorem log_cost (k : ℕ) :
    (3:ℝ)^logWidth k ≤ 4 * ((k+1:ℕ):ℝ)^2 := by
  have h : (2:ℝ)^Nat.log 2 (k+1) ≤ ((k+1:ℕ):ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.succ_ne_zero k)
  apply (pow_le_pow_left₀ (by norm_num) (by norm_num : (3:ℝ) ≤ 2^2) (logWidth k)).trans
  rw [← pow_mul,mul_comm, pow_mul,logWidth,pow_succ (2:ℝ) (Nat.log 2 (k+1))]
  nlinarith [pow_le_pow_left₀ (by positivity) h 2]

def few (k : ℕ) (D : ViewObserver k) : Prop :=
  ∃ y : Bits (dimension k),
    4 * (exceptional (responseTable k D y) (logWidth k) (logSize k)).card ≤ logWidth k

theorem sparse_security {P : Polynomial ℕ} (D : ∀ k, ViewObserver k)
    (hd : Small D P) (hl : Hard cubic) :
    ∃ ε : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (ε k)) ∧
      ∀ k ≥ 3, few k (D k) →
        advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k) ≤ ε k := by
  obtain ⟨b,hb,hu⟩ := uniform_columns P hl
  have hsmall : negligible (fun k ↦ ENNReal.ofReal ((1/2)^cubic k)) := by
    refine negligible_of_le ?_ DiscreteGaussianTail.half_pow_negligible
    intro k
    have hc : k ≤ cubic k := (Nat.le_succ k).trans (Nat.le_self_pow (by decide) _)
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one (by norm_num) (by norm_num) hc)
  let Q : Polynomial ℕ := 4*(Polynomial.X+1)^2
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
  rintro k hk ⟨y,hy⟩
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
  refine (sparse_pool _ _ hs (log_le k) hf hb0 ht hy).trans ?_
  simp only [loss,Q,R,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_X,
    Polynomial.eval_pow,Polynomial.eval_ofNat,Polynomial.eval_one,Flip.Original.size_eq,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  refine mul_le_mul (log_cost k) ?_ (by positivity) (by positivity)
  gcongr <;> exact log_fit k

theorem secure_of_few {P : Polynomial ℕ} (D : ∀ k, ViewObserver k)
    (hd : Small D P) (hl : Hard cubic) (hc : ∀ᶠ k in atTop, few k (D k)) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) := by
  obtain ⟨ε,hε,h⟩ := sparse_security D hd hl
  refine negligible_of_eventuallyLE ?_ hε
  filter_upwards [eventually_ge_atTop 3,hc] with k hk h' using
    ENNReal.ofReal_le_ofReal (h k hk h')

theorem necessary_orders {P : Polynomial ℕ} (D : ∀ k, ViewObserver k)
    (hd : Small D P) (hl : Hard cubic)
    (h : ¬ negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k)))) :
    ∃ᶠ k in atTop, ∀ y : Bits (dimension k), ∃ J : Finset ℕ,
      logWidth k < 4*J.card ∧ ∀ j ∈ J, reach (logWidth k) < j ∧ j ≤ logSize k ∧
        threshold (dimension k) (logSize k) j < |Color.total (responseTable k (D k) y) j| := by
  have hf : ∃ᶠ k in atTop, ¬ few k (D k) := by
    unfold Filter.Frequently
    simp only [not_not]
    exact fun he ↦ h (secure_of_few D hd hl he)
  refine hf.mono fun k hk y ↦ ?_
  exact ⟨exceptional (responseTable k (D k) y) (logWidth k) (logSize k),
    lt_of_not_ge fun he ↦ hk ⟨y,he⟩,fun _ hj ↦ exceptional_large _ (log_le k) hj⟩

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
