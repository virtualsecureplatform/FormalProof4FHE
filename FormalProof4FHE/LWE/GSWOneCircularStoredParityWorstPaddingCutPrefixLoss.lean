import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutPrefixTest

/-! # A unique global cut and locally feasible assignments -/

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


variable (u : Centers k m) (F : System k → Bool)
  (Q : (Fin m → Bool) → Questions k n)

def fullPrefixes (d : ℕ) (s : Secret k) (X : System k) :=
  (∀ t, F (labelInput k t X) = true ↔ t = s ∨ t = fun i ↦ !s i) ∧
  ∀ p, prefixStrategy k (Q p) u p F X d

noncomputable def prefixLoss (hk : 3 ≤ k) (r : Slots k) (d : ℕ) :=
  rowMean k hk r (fun s e C ↦ if fullPrefixes k u F Q d s (plainCut k C s e)
    then (0:ℝ) else 1)

private theorem mean_compare {α : Type} [Fintype α] (μ : ProbComp α)
    (f g : α → ℝ) (h : ∀ x, x ∈ support μ → f x ≤ g x) :
    expectation μ f ≤ expectation μ g := by
  unfold expectation
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : x ∈ support μ
  · exact mul_le_mul_of_nonneg_left (h x hx) ENNReal.toReal_nonneg
  simp [probOutput_eq_zero_of_not_mem_support hx]

theorem prefix_pointwise (d : ℕ) (s : Secret k)
    (e : Edge k → ZMod (Disclosure.Selective.Counts.radixSize k * Disclosure.Selective.Counts.radixSize k))
    (he : ∀ l, (LatticeCrypto.centeredRepr (e l)).natAbs ≤ narrowPrecision k)
    (C : Coefficients k) :
    (if fullPrefixes k u F Q d s (plainCut k C s e) then (0:ℝ) else 1) ≤
      (if readsCut k F (narrowPrecision k) C then (0:ℝ) else 1) +
      ∑ p, (1 - outputValue k (prefixTest k (Q p) u p F d) (plainCut k C s e)) := by
  let X := plainCut k C s e
  let G := fun p ↦ prefixTest k (Q p) u p F d
  have hn (p) (_ : p ∈ Finset.univ) : 0 ≤ 1 - outputValue k (G p) X := by
    simp only [outputValue]; cases G p X <;> simp
  by_cases hr : readsCut k F (narrowPrecision k) C
  · rw [ite_eq_left hr,zero_add]
    by_cases ht : ∀ p, G p X = true
    · have ha : fullPrefixes k u F Q d s X := by
        refine ⟨fun t ↦ ?_,fun p ↦ prefix_strategy k (Q p) u p F X (ht p)⟩
        rw [show X = plainCut k C s e from rfl,label_plain,hr s e he,cut_fiber]
      rw [ite_eq_left ha]
      exact Finset.sum_nonneg hn
    obtain ⟨p,hp⟩ := not_forall.mp ht
    refine le_trans ?_ (Finset.single_le_sum hn (Finset.mem_univ p))
    have hzero : outputValue k (G p) X = 0 := by
      simp [outputValue,Bool.eq_false_iff.mpr hp]
    rw [hzero]
    split <;> norm_num
  rw [ite_eq_right hr]
  refine le_trans ?_ (le_add_of_nonneg_right (Finset.sum_nonneg hn))
  split <;> norm_num

private theorem add_means {α : Type} [Fintype α] (μ : ProbComp α) (f g : α → ℝ) :
    expectation μ (fun x ↦ f x + g x) = expectation μ f + expectation μ g := by
  simp only [expectation,mul_add,Finset.sum_add_distrib]

theorem prefix_union (hk : 3 ≤ k) (r : Slots k) (d : ℕ) :
    prefixLoss k u F Q hk r d ≤ cutRisk k F (narrowPrecision k) +
      ∑ p, (1 - nativeMean k hk r (prefixTest k (Q p) u p F d)) := by
  let H := fun s e C ↦ (if readsCut k F (narrowPrecision k) C then (0:ℝ) else 1) +
    ∑ p, (1 - outputValue k (prefixTest k (Q p) u p F d) (plainCut k C s e))
  refine le_trans (b := rowMean k hk r H) ?_ ?_
  · apply mean_compare
    intro s _
    apply mean_compare
    intro e hx
    apply Finset.expect_le_expect
    intro C _
    apply prefix_pointwise
    intro l
    exact (trim_norm k hk _).trans (narrow_support_bound k _
      (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ e hx (r l)))
  simp only [rowMean,H,Finset.expect_add_distrib,Finset.expect_sum_comm,
    Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty,
    add_means,Span.sum_E,SquaredBias.expectation_sub,expectation_const,
    native_rows,cutRisk,le_refl]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
