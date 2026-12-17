import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedOrientationLocalSum
import FormalProof4FHE.LWE.GSWOneCircularSearchRatio

/-! # A growing order controlled by the mean absolute discrepancy -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.Orientation
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Correction.Affine (Secret)
open Sum (inl inr)
variable (k : ℕ)
local notation "N" => dimension k
local notation "d" => depth k
local notation "w" => scale k ^ 3
local notation "H" => depth k * scale k ^ 3
local notation "Z" => Bits (H)
local notation "A" => Bits (depth k)
local notation "B" => Bits (H - depth k)

open GSWMixedStoredView Tangent
local notation "pp" => publicSamples k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "g" => native k
local notation "save" => storeTranscript (native k) (n := N) (p := pp)
local notation "C" => GSWQuadraticPreimageGSW.columns (native k) N
local notation "L" => TFHE.Gadget.Base.Parameters.levels (native k)

open Tangent.Clique.Direct.Reorder (template orbit_bound)
open Tangent.Clique.Direct.Reorder.Swap (path)
open Tangent.Clique.Direct.Complement (mark zero_score real_score)
local notation "Perm" => Equiv.Perm (Fin (dimension k))
variable (D : ViewObserver k)

open Tangent.Clique.Direct.Flip.Original (size size_eq)
open Filter

noncomputable def factor (r j : ℕ) : ℝ := ↑((loss size (r+1) 0).eval j)

variable (a : ℕ → ℝ)

noncomputable def reach (j : ℕ) :=
  Nat.findGreatest (fun r ↦ factor r j ^ 2 * a j ≤ 1) j

theorem affordable (ha : negligible (fun j ↦ ENNReal.ofReal (a j))) (r : ℕ) :
    ∀ᶠ j in atTop, factor r j ^ 2 * a j ≤ 1 := by
  have hz := negligible_polynomial_mul ha ((loss size (r+1) 0)^2) 0
  simp only [pow_zero,one_mul,Polynomial.eval_pow] at hz
  filter_upwards [hz.eventually (gt_mem_nhds (show (0:ℝ≥0∞) < 1 by norm_num))] with j hj
  change ↑(((loss size (r+1) 0).eval j)^2) * ENNReal.ofReal (a j) < 1 at hj
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_lt_one,Nat.cast_pow] at hj
  exact hj.le

theorem unbounded (ha : negligible (fun j ↦ ENNReal.ofReal (a j))) :
    Tendsto (reach a) atTop atTop := by
  refine tendsto_atTop.2 fun r ↦ ?_
  filter_upwards [affordable a ha r,eventually_ge_atTop r] with j hj hr
  exact Nat.le_findGreatest (P := fun t ↦ factor t j ^ 2 * a j ≤ 1) hr hj

theorem reach_bound (ha : negligible (fun j ↦ ENNReal.ofReal (a j))) :
    ∀ᶠ j in atTop, factor (reach a j) j ^ 2 * a j ≤ 1 := by
  filter_upwards [affordable a ha 0] with j hj
  exact Nat.findGreatest_spec (P := fun t ↦ factor t j ^ 2 * a j ≤ 1) (Nat.zero_le j) hj

theorem square_bound {f : Perm → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (h : Mixed (reach a k + 1) [] f b) (hm : b + massAbs f ≤ a k)
    (hr : factor (reach a k) k ^ 2 * a k ≤ 1) (σ : Perm) :
    |f σ| ^ 2 ≤ a k := by
  have hn : 0 ≤ a k :=
    (add_nonneg hb (Finset.expect_nonneg fun _ _ ↦ abs_nonneg _)).trans hm
  have hf : 0 ≤ factor (reach a k) k := Nat.cast_nonneg _
  have he : |f σ| ≤ factor (reach a k) k * a k :=
    (mixed_bound _ k (size_eq k) _ [] f b hb h σ).trans (mul_le_mul_of_nonneg_left hm hf)
  refine (pow_le_pow_left₀ (abs_nonneg _) he 2).trans ?_
  rw [mul_pow,sq (a k),← mul_assoc]
  exact mul_le_of_le_one_left hn hr

theorem local_approximation {f : Perm → ℝ} (h : LocalSum (reach a k) f)
    (hm : massAbs (centered k D) + massAbs (fun σ ↦ f σ - centered k D σ) ≤ a k)
    (hr : factor (reach a k) k ^ 2 * a k ≤ 1) (σ : Perm) :
    |f σ| ^ 2 ≤ a k := by
  refine square_bound k a le_rfl (local_cancel _ _ h) ?_ hr σ
  rw [zero_add]
  refine le_trans ?_ hm
  unfold massAbs
  rw [← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro τ _
  linarith only [abs_sub_abs_le_abs_sub (f τ) (centered k D τ)]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.Orientation
