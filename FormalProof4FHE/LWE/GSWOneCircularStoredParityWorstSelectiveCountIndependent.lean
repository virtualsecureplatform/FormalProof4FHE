import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountCarry

/-! # Independence of the projection from the visible key -/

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


local notation "Obs" => ((J) → R)
variable (H : HSeed k) (P : Lift.Image k → (Option (Fin (dimension k)) × Fin (count k) → ZMod (modulus k)) → Prop)

noncomputable def toll := edges k + penalty k + penalty k

theorem toll_small : negligible (fun j ↦ ENNReal.ofReal (toll j)) :=
  negligible_ofReal_add (negligible_ofReal_add edges_small penalty_small) penalty_small

noncomputable def shifted (u : Yspace) :=
  expectation (key s) fun X ↦
    if P (Lift.project k H X + u) (visible k X) then (1:ℝ) else 0

noncomputable def independentRate :=
  expectation ($ᵗ Yspace) fun y ↦ expectation (key s) fun X ↦
    if P y (visible k X) then (1:ℝ) else 0


theorem shift_bound (hh : Tensor.Difference.coversAll H) (u v : Yspace) :
    shifted k s H P u ≤ shifted k s H P v + toll k := by
  obtain ⟨D,hd,hs⟩ := signed_lift k H hh (v-u)
  refine (rotation_loss k s D (fun X ↦ P (Lift.project k H X + u) (visible k X))).trans ?_
  rw [toll,← add_assoc]
  refine add_le_add (le_trans ?_ (add_le_add le_rfl (border_bound k s))) le_rfl
  unfold shifted
  rw [← expectation_add]
  apply Span.mono_E
  intro X
  simp only [rotate_visible k D hs]
  by_cases hx : border k X
  · rw [ite_eq_left hx]
    split_ifs <;> norm_num
  rw [ite_eq_right hx,add_zero,rotate_exact k D hs X hx,map_add,hd,add_assoc,sub_add_cancel]

theorem mean_shifted :
    expectation ($ᵗ Yspace) (shifted k s H P) = independentRate k s P := by
  unfold shifted independentRate
  rw [swap ($ᵗ Yspace),swap ($ᵗ Yspace)]
  apply congrArg (expectation _)
  funext X
  rw [SquaredBias.expectation_uniform_eq_sum_div,SquaredBias.expectation_uniform_eq_sum_div]
  refine congrArg (fun x : ℝ ↦ x / _) ?_
  exact Fintype.sum_equiv (Equiv.addLeft (Lift.project k H X)) _ _ fun _ ↦ rfl

theorem conditional_independence (hh : Tensor.Difference.coversAll H) :
    |shifted k s H P 0 - independentRate k s P| ≤ toll k := by
  rw [← mean_shifted k s H P]
  have ha := expectation_const ($ᵗ Yspace) (shifted k s H P 0)
  have hb := expectation_const ($ᵗ Yspace) (toll k)
  refine abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr ?_,sub_le_iff_le_add'.mpr ?_⟩
  · rw [← ha,← hb,← expectation_add]
    exact Span.mono_E _ (shift_bound k s H P hh 0)
  rw [← ha,← hb,← expectation_add]
  exact Span.mono_E _ fun y ↦ shift_bound k s H P hh y 0

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
