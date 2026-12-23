import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutShearCost

/-! # Amplification with polynomial radius and circuit cost -/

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

noncomputable def spreadSize (L : Polynomial ℕ) := (size * (L+1))^2

noncomputable def boostCost (J L : Polynomial ℕ) := shearCost J (L+1) (spreadSize L)

noncomputable def boostRadius (b : ℕ) (L : Polynomial ℕ) := b + N*(2*(spreadSize L).eval k)

theorem amplify_decoding (hk : 1 ≤ k) (J L : Polynomial ℕ) (g : System k → Secret k)
    (hg : ∀ i, Builds (systemWires k) {fun X ↦ g X i} (J.eval k)) (b : ℕ) :
    ∃ F : System k → Bool, Builds (systemWires k) {F} ((boostCost J L).eval k) ∧
      soundTest k F b ∧
      (((L.eval k : ℕ):ℝ)+1) * (1 - equationRisk k g (boostRadius k b L)) *
        maskLoss k F b ≤ 2 := by
  let m := (spreadSize L).eval k
  let d := Nat.log 2 m + 1
  let t : ℝ := ((L.eval k : ℕ):ℝ)+1
  let r : ℝ := 1 / (N*t)
  have hn : 0 < N := by change 0 < 2*(k+1)^5*1; positivity
  have ht : 0 < t := by unfold t; positivity
  have he : m = (N*(L.eval k+1))^2 := by simp [m,spreadSize,size_eq]
  have hm : 0 < m := by rw [he]; positivity
  have hd : 2^d ≤ 2*m := by
    rw [show d = Nat.log 2 m + 1 from rfl,pow_succ,mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hm.ne')
  have hr : 1 ≤ r^2 * ((m:ℝ)+1) := by
    have h : r^2 * (m:ℝ) = 1 := by
      rw [he]
      simp only [Nat.cast_pow,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      unfold r t
      field_simp
      change (↑(binaryDimension k) : ℝ)^2 = (↑(binaryDimension k * 1) : ℝ)^2
      rw [mul_one]

    rw [mul_add,h,mul_one]
    exact le_add_of_nonneg_right (sq_nonneg _)
  obtain ⟨F,hF,hs,h⟩ := shear_amplify k hk J (L+1) (spreadSize L) g hg b d
    (Nat.lt_pow_succ_log_self Nat.one_lt_two m) r (by unfold r; positivity) hr
  refine ⟨F,hF,hs,?_⟩
  have hle : equationRisk k g (b+N*2^d) ≤ equationRisk k g (boostRadius k b L) := by
    apply Finset.expect_le_expect
    intro A _
    have hdec : decodes k g (boostRadius k b L) A → decodes k g (b+N*2^d) A :=
      fun h' s e he' ↦ h' s e (fun j ↦ (he' j).trans (Nat.add_le_add_left (Nat.mul_le_mul_left N hd) b))
    split <;> split <;> norm_num
    grind
  have hp : 0 ≤ maskLoss k F b := by
    apply Finset.expect_nonneg
    intro A _
    split <;> norm_num
  simp only [Polynomial.eval_add,Polynomial.eval_one,Nat.cast_add,Nat.cast_one] at h
  have hu : t * (N*r) = 1 := by unfold r; field_simp
  rw [hu,show (1:ℝ)+1 = 2 by norm_num] at h
  exact le_trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (sub_le_sub_left hle 1) ht.le).trans
      (le_add_of_nonneg_left zero_le_one)) hp) h

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
