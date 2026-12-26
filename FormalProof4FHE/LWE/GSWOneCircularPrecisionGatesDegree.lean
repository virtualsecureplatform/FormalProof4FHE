import FormalProof4FHE.LWE.GSWOneCircularPrecisionGatesRate

/-! # Degree fourteen and reusable correctness for the original fresh sampler -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.PrecisionGates
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix
  (atRoot smaller square_bound poly_mono index_negligible)
open NativeBlock (Price Apart Consistent shortfall)
open NativeInterior (outside outside_fixed outside_offset tagged)
open NativeMeasure (law real_law zero_law)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open Switch.Slice.Partial.Graph.Gates (independent)
open Tangent.Clique.Direct.Reorder.Block.Fixed

open Switch.Slice (whole)
open PrecisionBudget (Uses Thin limit)
open NativeParity (offset offset_run)
open NativePublic (run)
open NativePatch (patch)
open StoredParity.Circuit.Correction

section

open PrecisionBudget (span)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (grows)
open Operational (growth_bound Reusable Through native_correct)

/-- The ratio of d to the product of word width and logarithmic precision
tends to zero. Only the ordinary binary LWE game uses d. -/
def DimensionBound (d : ℕ → ℕ) : Prop :=
  ∀ c : ℕ, ∀ᶠ i in atTop, c*d i < (span i+1)*(i+1)^2

theorem at_root (i : ℕ) (hi : 9 ≤ i) : (atRoot i+1)^2 ≤ 9*(i+1) := by
  have hh : 3 ≤ Nat.sqrt i := Nat.le_sqrt.mpr hi
  have hs : (Nat.sqrt i)^2 ≤ i := by rw [sq]; exact Nat.le_sqrt.mp le_rfl
  calc
    _ ≤ (3*Nat.sqrt i)^2 := Nat.pow_le_pow_left (by unfold atRoot; omega) _
    _ = 9*(Nat.sqrt i)^2 := by ring
    _ ≤ _ := by omega

theorem DimensionBound.transfer {d : ℕ → ℕ} (h : DimensionBound d) (c : ℕ) :
    ∀ᶠ i in atTop, c*d (atRoot i) < (span i+1)*(i+1) := by
  filter_upwards [grows.eventually (h (9*c)),smaller,eventually_ge_atTop 9] with i hi hk hn
  have hm : span (atRoot i) ≤ span i := Nat.log_mono_right (Nat.succ_le_succ hk)
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le 9)
  rw [← mul_assoc]
  exact hi.trans_le ((Nat.mul_le_mul (Nat.add_le_add_right hm 1) (at_root i hn)).trans_eq (by ring))

theorem degree_fourteen (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i)
    (hp : ∀ᶠ i in atTop, 0 < d i) (hb : DimensionBound d) (hl : Hard d) :
    Reusable fresh ∧ Through fresh 14 := by
  refine ⟨native_correct,?_⟩
  intro P f hP hf
  apply threshold d hd hl P f hf
  filter_upwards [grows.eventually hp,hb.transfer 1,hb.transfer (16*P.eval 1)] with i hi hx hh
  rw [one_mul] at hx
  have hw : span i+1 ≤ i+1 := Nat.log_lt_self 2 (Nat.succ_ne_zero i)
  have hu : d (atRoot i) ≤ (i+1)^5 := by
    refine hx.le.trans ((Nat.mul_le_mul_right _ hw).trans ?_)
    rw [← sq]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  refine ⟨hi,hu,?_⟩
  calc
    _ ≤ 16*d (atRoot i) * (P.eval 1 * (i+1)^14) :=
      Nat.mul_le_mul_left _ (growth_bound P hP _)
    _ = (16*P.eval 1*d (atRoot i)) * (i+1)^14 := by ring
    _ < ((span i+1)*(i+1)) * (i+1)^14 := Nat.mul_lt_mul_of_pos_right hh (by positivity)
    _ = _ := by ring

/-- Twice the word width. This dimension belongs to the LWE assumption. -/
def twoWidths (i : ℕ) := 2*(i+1)^2

theorem twoWidths_fits (i : ℕ) : twoWidths i ≤ dimension i := by
  rw [Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))

theorem twoWidths_bound : DimensionBound twoWidths := by
  intro c
  filter_upwards [eventually_ge_atTop (2^(c*2))] with i hi
  have hh : c*2 ≤ span i := Nat.le_log_of_pow_le (by decide) (hi.trans (Nat.le_succ i))
  rw [twoWidths,← mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)

/-- The keys, public rows and fresh errors in both conclusions use the
native parameter family. There is no dimension switch in key generation. -/
theorem twoWidths_family (hl : Hard twoWidths) : Reusable fresh ∧ Through fresh 14 :=
  degree_fourteen twoWidths twoWidths_fits (Eventually.of_forall fun i ↦ by
    unfold twoWidths
    positivity) twoWidths_bound hl

end

end FormalProof4FHE.LWE.GSWOneCircular.PrecisionGates
