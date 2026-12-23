import FormalProof4FHE.LWE.GSWOneCircularReorderLogWindow

/-! # A necessary growth rate for the surviving signed coefficients -/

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

theorem scaled_choose {m n : ℕ} (hm : m ≤ n) (j : ℕ) :
    n^j * m.choose j ≤ m^j * n.choose j := by
  induction j with
  | zero => simp
  | succ j ih =>
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos j)
    rw [mul_assoc,mul_assoc (m^(j+1)),Nat.choose_succ_right_eq,Nat.choose_succ_right_eq,
      pow_succ,pow_succ]
    have h : n * (m-j) ≤ m * (n-j) := by
      by_cases h : j ≤ m
      · rw [Nat.mul_sub,Nat.mul_sub,mul_comm n m]
        exact Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hm) _
      · simp [Nat.sub_eq_zero_of_le (le_of_not_ge h)]
    calc
      _ = n^j * m.choose j * (n * (m-j)) := by ring
      _ ≤ m^j * n.choose j * (m * (n-j)) := Nat.mul_le_mul ih h
      _ = _ := by ring

theorem share_le {n m j : ℕ} (hm : m ≤ n) (hn : 0 < n) (hj : j ≤ m) :
    share n m j ≤ ((m:ℝ)/n)^j := by
  have hc : (0:ℝ) < n.choose j := by exact_mod_cast Nat.choose_pos (hj.trans hm)
  rw [share,div_pow,div_le_div_iff₀ hc (by positivity),mul_comm (m.choose j:ℝ)]
  exact_mod_cast scaled_choose hm j

noncomputable def threshold (n m j : ℕ) := ((n:ℝ)/(2*m))^j

theorem exceptional_large {n m u j : ℕ} (f : Groups n → ℝ)
    (hm : m ≤ n) (h : j ∈ exceptional f u m) :
    reach u < j ∧ j ≤ m ∧ threshold n m j < |Color.total f j| := by
  obtain ⟨hj,hr,hc⟩ := Finset.mem_filter.mp h
  have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  refine ⟨hr,hj',?_⟩
  have hm0 : 0 < m := by omega
  have hn : 0 < n := by omega
  by_contra! he
  have hp : 0 ≤ share n m j := by unfold share; positivity
  have h0 : 0 ≤ threshold n m j := by unfold threshold; positivity
  apply (not_le_of_gt hc)
  refine (mul_le_mul he (share_le hm hn hj') hp h0).trans_eq ?_
  rw [threshold,← mul_pow]
  congr 1
  field_simp

theorem secure_of_order_bound {P : Polynomial ℕ} (D : ∀ k, ViewObserver k)
    (hd : Small D P) (hl : Hard cubic)
    (hc : ∀ᶠ k in atTop, ∃ y : Bits (dimension k), ∀ j, reach (logWidth k) < j →
      j ≤ logSize k → |Color.total (responseTable k (D k) y) j| ≤
        threshold (dimension k) (logSize k) j) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) := by
  classical
  let good := fun k (y : Bits (dimension k)) ↦ ∀ j, reach (logWidth k) < j →
    j ≤ logSize k → |Color.total (responseTable k (D k) y) j| ≤
      threshold (dimension k) (logSize k) j
  let pick := fun k ↦ if h : ∃ y, good k y then Classical.choose h else fun _ ↦ false
  apply (surviving_iff D pick hd hl).mpr
  refine negligible_of_eventuallyLE ?_ DiscreteGaussianTail.half_pow_negligible
  filter_upwards [hc] with k hk
  have hg : good k (pick k) := by
    have h : ∃ y, good k y := hk
    dsimp only [pick]
    rw [dite_eq_left h]
    exact Classical.choose_spec h
  have h0 : exceptional (responseTable k (D k) (pick k)) (logWidth k) (logSize k) = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun j hj ↦ ?_
    obtain ⟨h1,h2,h3⟩ := exceptional_large _ (log_le k) hj
    exact (not_le_of_gt h3) (hg j h1 h2)
  simp [surviving,retained,h0]

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
