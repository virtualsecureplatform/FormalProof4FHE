import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutPrefixLoss

/-! # Simultaneous feasibility under binary-secret LWE -/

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


open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled eventually_small)

theorem prefix_native_bound (hl : Hard dimension) (L P : Polynomial ℕ) (d : ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ i (hk : 3 ≤ i) (r : Slots i) {m : ℕ} (u : Centers i m)
        (F : System i → Bool) (Q : (Fin m → Bool) → Questions i (L.eval i)),
        2^m ≤ P.eval i → prefixLoss i u F Q hk r d ≤
          cutRisk i F (narrowPrecision i) + ((P.eval i : ℕ) : ℝ) *
            (cutRisk i F (narrowPrecision i) + ε i) := by
  let J := strategyCost (L+1) (d+1)
  obtain ⟨ε,hε,he⟩ := face_secure hl J
  obtain ⟨δ,hδ,hd⟩ := independent_cut_secure hl J
  refine ⟨_,negligible_ofReal_add (scaled P hε) hδ,?_⟩
  intro i hk r m u F Q hm
  let a := cutRisk i F (narrowPrecision i) + (((P.eval i : ℕ) : ℝ)*ε i + δ i)
  have hp : (2:ℝ)^m ≤ P.eval i := by exact_mod_cast hm
  have hb (p : Fin m → Bool) :
      1 - nativeMean i hk r (prefixTest i (Q p) u p F d) ≤ a ∧ 0 ≤ a := by
    let G := prefixTest i (Q p) u p F d
    have hg := prefix_test_gates i (Q p) u p F L rfl d
    have ht := he i hk r (centerMask i u) (fillCenters i u p) G hg
    have hu := hd i hk r (fun _ ↦ false) G hg
    rw [← native_uniform_gap] at hu
    have hl' := prefix_lower i hk r u p F G (prefix_test_safe i (Q p) u p F d)
    have hx := (mul_le_mul_of_nonneg_left ((le_abs_self _).trans ht) (show (0:ℝ) ≤ 2^m by positivity)).trans
      (mul_le_mul_of_nonneg_right hp ((abs_nonneg _).trans ht))
    constructor
    · change 1 - nativeMean i hk r G ≤ _
      unfold a
      linarith only [hx,hl',(abs_le.mp hu).1]
    have hr : 0 ≤ cutRisk i F (narrowPrecision i) := by
      apply Finset.expect_nonneg
      intro C _
      split <;> norm_num
    exact add_nonneg hr (add_nonneg (mul_nonneg (Nat.cast_nonneg _) ((abs_nonneg _).trans ht))
      ((abs_nonneg _).trans hu))
  refine (prefix_union i u F Q hk r d).trans (add_le_add le_rfl ?_)
  refine le_trans (b := ∑ _p : Fin m → Bool, a) (Finset.sum_le_sum (fun p _ ↦ (hb p).1)) ?_
  simpa using mul_le_mul_of_nonneg_right hp (hb (fun _ ↦ false)).2

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
