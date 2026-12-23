import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutWindowCarry

/-! # Recovery with every body digit except a logarithmic window -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate

variable (k : ℕ)

variable {n m d : ℕ}



open Disclosure.Selective.Counts (radixSize)
open TFHE.NoiseBounds
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "NoiseT" => Edge k → T
local notation "N" => dimension k
local notation "E₀" => Fintype.card (Edge k)


local notation "Z" => ZMod (radixSize k)

local notation "D" => radixSize k


open Tangent.Clique.Direct.Flip.Original (size size_eq)

noncomputable def windowSize := 2 ^ (Nat.log 2 (N*N) + 1)

theorem window_size :
    E₀ ≤ windowSize k ∧ windowSize k ≤ 2*(N*N) := by
  have hn : 0 < N := by change 0 < 2*(k+1)^5*1; positivity
  have he : E₀ ≤ N*N := by
    simpa only [Fintype.card_prod,Fintype.card_fin] using
      (Fintype.card_le_of_injective (Subtype.val : Edge k → Fin N × Fin N) Subtype.val_injective)
  refine ⟨he.trans (Nat.lt_pow_succ_log_self Nat.one_lt_two (N*N)).le,?_⟩
  rw [windowSize,pow_succ,mul_comm]
  exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by positivity))

theorem window_eventually :
    ∀ᶠ i in atTop, Real.exp (∑ j, boundaryMass i (windowObs i (windowSize i)) j) ≤ 3 := by
  filter_upwards [separated_eventually (size*size),eventually_ge_atTop 1] with i he hi'
  rw [Polynomial.eval_mul,size_eq] at he
  obtain ⟨hn,hu⟩ := window_size i
  have ht := hu.trans he.le
  have hd : 1 < radixSize i := by
    have hp : 0 < dimension i := by change 0 < 2*(i+1)^5*1; positivity
    have hq : 0 < dimension i * dimension i := Nat.mul_pos hp hp
    omega
  have hm : windowSize i ∣ radixSize i := by
    rw [Disclosure.Selective.Counts.radix_size i hi',windowSize] at ht ⊢
    exact pow_dvd_pow _ ((Nat.pow_le_pow_iff_right Nat.one_lt_two).mp ht)
  refine le_trans (Real.exp_le_exp.mpr ?_) Real.exp_one_lt_three.le
  refine le_trans (Finset.sum_le_sum (fun j _ ↦ window_boundary i hd hm j)) ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_div_assoc,mul_one,
    div_le_iff₀ (by unfold windowSize; positivity),one_mul]
  exact Nat.cast_le.mpr hn

theorem window_hard (hl : Hard dimension) (J M : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (hk : 3 ≤ i) (r : Slots i)
        (g : Fin (M.eval i) → System i → Secret i),
        (∀ a o, Builds (systemWires i) {fun X ↦ g a X o} (J.eval i)) →
        retainedHit i hk r (windowObs i (windowSize i)) g ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := retained_hard hl J M 3
  refine ⟨ε,hε,?_⟩
  filter_upwards [window_eventually,h] with i he hi'
  intro hk r g hg
  exact hi' hk r _ g (window_regular i _) (by simpa only [Polynomial.eval_ofNat,Nat.cast_ofNat]
    using he) hg

theorem unchanged_recovery (hk : 3 ≤ k) (r : Slots k) (R : Observation k)
    (hr : regularObservation k R) (g : Fin m → System k → Secret k)
    (hg : ∀ X Y, sameObservation k R X Y → Set.range (fun a ↦ g a X) =
      Set.range (fun a ↦ g a Y)) :
    genuineSuccess k hk r g = retainedHit k hk r R g := by
  have h (s : Secret k) (e : NoiseT) (A : Coefficients k) (b : Coins k) :
      (∃ a, g a (randomizedRows k R A s e b) = s) ↔ ∃ a, g a (equations k A s e) = s := by
    have he := hg _ _ (randomized_same k R hr A s e b)
    exact (Set.ext_iff.mp he s).symm
  simp only [retainedHit,genuineSuccess,rowMean,h,Finset.expect_const Finset.univ_nonempty]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
