import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutShearCheck

/-! # Circuit size and success probability for a list of shifts -/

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



open Tangent.Clique.Direct.Flip.Original (size size_eq)

noncomputable def shearCost (J L M : Polynomial ℕ) :=
  L * (size*M+1) * (testCost (injectCost+J)+1)

theorem shear_gates (hk : 1 ≤ k) (J L M : Polynomial ℕ) (g : System k → Secret k)
    (hg : ∀ i, Builds (systemWires k) {fun X ↦ g X i} (J.eval k))
    (b d : ℕ) (z : Fin (L.eval k) → ShearSeed k (M.eval k)) :
    Builds (systemWires k) {shearCheck k g b d z} ((shearCost J L M).eval k) := by
  let P := fun p X ↦ accepts k (shearCandidate k g d z p) b X = true
  have h (p) : Builds (systemWires k) {fun X ↦ decide (P p X)}
      ((testCost (injectCost+J)).eval k) := by
    have ht (i) : Builds (systemWires k) {fun X ↦ shearCandidate k g d z p X i}
        ((injectCost+J).eval k) := by
      let y := shearOffset k d (z p.1) p.2
      rw [Polynomial.eval_add]
      simpa only [y,pull,Set.image_singleton,Function.comp_def,shearCandidate] using!
        (add_rows_gates k hk y).series ((hg i).subst (addRows k y))
    simpa [P] using accepts_gates k hk _ _ ht b
  have ht := table_or P h
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at ht
  simp only [shearCost,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,size_eq]
  refine ht.series (n := 0) (.wires (Set.singleton_subset_iff.mpr ?_))
  apply Set.mem_singleton_iff.mpr
  funext X
  apply Bool.eq_iff_iff.mpr
  simp only [shearCheck,decide_eq_true_eq,P]

theorem shear_amplify (hk : 1 ≤ k) (J L M : Polynomial ℕ) (g : System k → Secret k)
    (hg : ∀ i, Builds (systemWires k) {fun X ↦ g X i} (J.eval k))
    (b d : ℕ) (hd : M.eval k < 2^d)
    (r : ℝ) (hr : 0 ≤ r) (hm : 1 ≤ r^2 * (((M.eval k : ℕ):ℝ)+1)) :
    ∃ F : System k → Bool, Builds (systemWires k) {F} ((shearCost J L M).eval k) ∧
      soundTest k F b ∧
      (1 + ((L.eval k : ℕ):ℝ) * (1 - equationRisk k g (b + N*2^d))) *
        maskLoss k F b ≤ 1 + ((L.eval k : ℕ):ℝ) * (N*r) := by
  obtain ⟨z,hz⟩ := shear_cover k hk hd (L.eval k) g (b + N*2^d) r hr hm
  refine ⟨_,shear_gates k hk J L M g hg b d z,shear_sound k g b d z,?_⟩
  have hp : 0 ≤ 1 - equationRisk k g (b + N*2^d) := by
    rw [← decoding_complement]
    apply Finset.expect_nonneg
    intro A _
    unfold flag
    split <;> norm_num
  exact (mul_le_mul_of_nonneg_left (shear_miss k g b d z) (by positivity)).trans hz

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
