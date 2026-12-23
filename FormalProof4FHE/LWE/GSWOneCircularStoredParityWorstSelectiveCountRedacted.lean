import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountIndependent
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSolverGates

/-! # Uniform SIS with the visible key as auxiliary information -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Restriction
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Fragile (grid prime removed pairs mass altered)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "key" => fixedRealView (p := publicSamples k) (native k) (fresh k)
variable (s : Secret k)

open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)

local notation "R" => ZMod (modulus k)
local notation "W" => GSWOneCircular.weight k
local notation "L" => GSWOneCircular.cutoff k

variable (B : Batch k)


open Correction.Affine.Rigidity.Public (swap)
open Correction.Affine.Rigidity.Public.Rows (index)
open Correction.Affine.Rigidity.Public.Rows.Projection (HSeed Columns Lift.Image Lift.project pack)
local notation "J" => Option (Fin N) × Fin M
local notation "U" => ZMod W
open Correction.Affine.Rigidity.Public.Rows.Projection
open LeftoverHash
local notation "Yspace" => Lift.Image k


abbrev Observation (j : ℕ) := Option (Fin (dimension j)) × Fin (count j) → ZMod (modulus j)
variable (D : Columns k → Observation k → Prop)

def testAt (H : HSeed k) (y : Yspace) := D (pack k H y.1 y.2)

noncomputable def linked :=
  expectation ($ᵗ HSeed k) fun H ↦ expectation (key s) fun X ↦
    if D (matrix k H (save X)) (visible k X) then (1:ℝ) else 0

noncomputable def separate :=
  expectation ($ᵗ Columns k) fun C ↦ expectation (key s) fun X ↦
    if D C (visible k X) then (1:ℝ) else 0


theorem unpack_columns (F : Columns k → ℝ) :
    expectation ($ᵗ Columns k) F =
    expectation ($ᵗ HSeed k) (fun H ↦ expectation ($ᵗ Yspace) fun y ↦
      F (pack k H y.1 y.2)) := by
  simp_rw [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  rw [← Fintype.expect_equiv (combine k) (fun p ↦ F ((combine k) p)) F (fun _ ↦ rfl)]
  rw [← Finset.univ_product_univ,Finset.expect_product]
  rfl

theorem linked_eq :
    linked k s D = expectation ($ᵗ HSeed k) fun H ↦ shifted k s H (testAt k D H) 0 := by
  simp only [linked,shifted,testAt,add_zero,matrix,readView_storeTranscript,Lift.project,
    AddMonoidHom.coe_mk,ZeroHom.coe_mk]

theorem separate_eq :
    separate k s D = expectation ($ᵗ HSeed k) fun H ↦ independentRate k s (testAt k D H) :=
  unpack_columns k _

theorem bad_seed_mean (hk : 3 ≤ k) :
    (expectation ($ᵗ HSeed k) fun H ↦
      if ¬ Tensor.Difference.coversAll H then (1:ℝ) else 0) ≤ (1/2:ℝ)^k := by
  have h := badSeed_small k hk
  rw [unpack_columns] at h
  simpa only [badSeed,seedOf,show ∀ H y, (combine k).symm
    (pack k H (Prod.fst (y : Yspace)) y.2) = (H,y) from fun _ _ ↦ rfl,expectation_const] using h

theorem event_range {A : Type} [Fintype A] (p : ProbComp A) (P : A → Prop) :
    (expectation p fun x ↦ if P x then (1:ℝ) else 0) ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · conv_lhs => rw [← expectation_const p (0:ℝ)]
    exact Span.mono_E _ fun _ ↦ by split <;> norm_num
  conv_rhs => rw [← expectation_const p (1:ℝ)]
  exact Span.mono_E _ fun _ ↦ by split <;> norm_num

theorem abs_average {A : Type} [Fintype A] (p : ProbComp A) (F G : A → ℝ) :
    |expectation p F - expectation p G| ≤ expectation p (fun x ↦ |F x - G x|) := by
  unfold expectation
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact Finset.sum_le_sum fun _ _ ↦ by rw [← mul_sub,abs_mul,abs_of_nonneg ENNReal.toReal_nonneg]


noncomputable def separation := toll k + (1/2:ℝ)^k

theorem separation_small : negligible (fun j ↦ ENNReal.ofReal (separation j)) :=
  negligible_ofReal_add toll_small DiscreteGaussianTail.half_pow_negligible


theorem bounded_mean {A : Type} [Fintype A] (p : ProbComp A)
    (F G : A → ℝ) (good : A → Prop) {t e : ℝ} (ht : 0 ≤ t)
    (hb : (expectation p fun a ↦ if ¬good a then (1:ℝ) else 0) ≤ e)
    (hf : ∀ a, F a ∈ Set.Icc (0:ℝ) 1) (hg : ∀ a, G a ∈ Set.Icc (0:ℝ) 1)
    (he : ∀ a, good a → |F a - G a| ≤ t) :
    |expectation p F - expectation p G| ≤ t + e := by
  refine (abs_average p F G).trans (le_trans ?_ (add_le_add le_rfl hb))
  rw [← expectation_const p t,← expectation_add]
  apply Span.mono_E
  intro a
  by_cases h : good a
  · rw [ite_eq_right (not_not.mpr h),add_zero]
    exact he a h
  rw [ite_eq_left h]
  exact abs_sub_le_iff.mpr ⟨by linarith [(hf a).2,(hg a).1],by linarith [(hg a).2,(hf a).1]⟩

theorem toll_pos : 0 ≤ toll k := by
  have hp : 0 ≤ penalty k := by unfold penalty; exact mul_nonneg (by positivity) (slack_pos k)
  exact add_nonneg (add_nonneg (show 0 ≤ edges k by unfold edges; positivity) hp) hp

theorem separation_bound (hk : 3 ≤ k) :
    |linked k s D - separate k s D| ≤ separation k := by
  rw [linked_eq,separate_eq]
  refine bounded_mean ($ᵗ HSeed k) _ _ Tensor.Difference.coversAll (toll_pos k)
    (bad_seed_mean k hk) ?_ ?_ (fun H hh ↦ conditional_independence k s H (testAt k D H) hh)
  · intro H
    exact event_range (key s) (fun X ↦ testAt k D H (Lift.project k H X + 0) (visible k X))
  intro H
  unfold independentRate
  constructor
  · conv_lhs => rw [← expectation_const ($ᵗ Yspace) (0:ℝ)]
    exact Span.mono_E _ fun y ↦ (event_range (key s) (fun X ↦ testAt k D H y (visible k X))).1
  conv_rhs => rw [← expectation_const ($ᵗ Yspace) (1:ℝ)]
  exact Span.mono_E _ fun y ↦ (event_range (key s) (fun X ↦ testAt k D H y (visible k X))).2

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
