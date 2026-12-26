import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutExhaustiveRisk

/-! # The local ambiguity survives exhaustive consistency checking -/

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

theorem exhaustive_eventually :
    ∀ᶠ i in atTop, cutRisk i (exhaustiveCut i (narrowPrecision i)) (narrowPrecision i)
      ≤ 2/(2:ℝ)^dimension i := by
  filter_upwards [separated_eventually (4*(2*(Polynomial.X+1)^4)+2),
    eventually_ge_atTop 3] with i he hk
  refine (exhaustive_risk i hk _ ?_).trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_ofNat,
    Polynomial.eval_X,Polynomial.eval_one] at he
  rw [mul_comm _ 2]
  exact he.le

theorem exhaustive_prefixes (hl : Hard dimension) (L P : Polynomial ℕ) (d : ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (hk : 3 ≤ i) (r : Slots i) {m : ℕ} (u : Centers i m)
        (Q : (Fin m → Bool) → Questions i (L.eval i)), 2^m ≤ P.eval i →
        let F := exhaustiveCut i (narrowPrecision i)
        cutRisk i F (narrowPrecision i) + prefixLoss i u F Q hk r d ≤ ε i := by
  obtain ⟨ε,hε,he⟩ := prefix_native_bound hl L P d
  refine ⟨_,negligible_ofReal_add collision_small (negligible_ofReal_add collision_small
    (scaled P (negligible_ofReal_add collision_small hε))),?_⟩
  filter_upwards [exhaustive_eventually] with i hr
  intro hk r m u Q hm
  exact add_le_add hr ((he i hk r u _ Q hm).trans (add_le_add hr
    (mul_le_mul_of_nonneg_left (add_le_add hr le_rfl) (Nat.cast_nonneg _))))

attribute [local irreducible] cutRisk prefixLoss in
theorem no_size_free_prefix_bound (hl : Hard dimension) (L P R : Polynomial ℕ) (d : ℕ) :
    ∀ᶠ i in atTop, ∃ F : System i → Bool, soundTest i F (narrowPrecision i) ∧
      ∀ (hk : 3 ≤ i) (r : Slots i) {m : ℕ} (u : Centers i m)
        (Q : (Fin m → Bool) → Questions i (L.eval i)), 2^m ≤ P.eval i →
        ((R.eval i : ℕ):ℝ) * (cutRisk i F (narrowPrecision i) + prefixLoss i u F Q hk r d) < 1 := by
  obtain ⟨ε,hε,he⟩ := exhaustive_prefixes hl L P d
  filter_upwards [he,eventually_small (scaled R hε)] with i hi' hs
  refine ⟨_,exhaustive_sound i _,?_⟩
  intro hk r m u Q hm
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hi' hk r u Q hm) (Nat.cast_nonneg _)) hs

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
