import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveIndependent
import FormalProof4FHE.LWE.GSWOneCircularMaskCellSuffix

/-! # Reduction to detecting the link between a linear code and the remaining controls -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Triangle.FreeMask.Extract (size shift binary_cost)
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public (swap)
open Correction.Affine.Rigidity.Public.Rows.Projection (raw)
open GSWMixedStoredView

open Correction.Affine.Rigidity.Public.Rows.Projection
open Correction.Affine.Rigidity.Public.Rows (Coords)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Elimination

noncomputable def incidentGap (k : ℕ) (S : Finset (Fin (dimension k))) (f : Guess k) :=
  linkGap k (incident k S) f (incident_affine k S).choose
    (fun u ↦ (Affine.genuine k).1 + u.val.1) (fun u ↦ u.val.2)

variable (S : ∀ j, Finset (Fin (dimension j)))
    (hr : ∀ᶠ j in Filter.atTop, (S j).card + j ≤ scale j ^ 5)

include hr in
theorem gap_transfer (hl : Hard depth) (B : Polynomial ℕ) (F : ∀ j, Guess j)
    (hf : ∀ j, Fits j (F j) (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal |wins j (F j) - incidentGap j (S j) (F j)|) := by
  have hd : Hard size := Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Suffix.raise
    depth_size Tangent.Clique.Direct.Reorder.Block.fits hl
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    (adjust_transfer hd B (fun j ↦ incident j (S j)) F hf (fun j ↦ incidentSlope j (S j)))
    (negligible_ofReal_add DiscreteGaussianTail.half_pow_negligible (peak_small hl (feedPoly+B))))
  filter_upwards [hr] with j hj
  apply ENNReal.ofReal_le_ofReal
  refine (abs_sub_le _ (adjustedRate j (incident j (S j)) (F j) (incidentSlope j (S j))) _).trans
    (add_le_add le_rfl ?_)
  rw [abs_sub_comm]
  refine gap_bounds j (incident j (S j)) (F j) (incident_affine j (S j)).choose
    (fun u ↦ (Affine.genuine j).1 + u.val.1) (fun u ↦ u.val.2) ?_ hj B (hf j)
      (incident_affine j (S j)).choose_spec
  rw [Fintype.card_coe]
  exact Affine.Digits.BinaryControls.card j (S j)

include hr in
theorem circular_iff_link (hl : Hard depth) :
    Circular ↔ ∀ (B : Polynomial ℕ) (F : ∀ j, Guess j), (∀ j, Fits j (F j) (B.eval j)) →
      negligible (fun j ↦ ENNReal.ofReal (incidentGap j (S j) (F j))) := by
  rw [circular_iff_oneWay (Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension depth_le hl)]
  constructor
  · intro hw B F hf
    refine negligible_of_le ?_ (negligible_ofReal_add (gap_transfer S hr hl B F hf) (hw B F hf))
    intro j
    apply ENNReal.ofReal_le_ofReal
    rw [abs_sub_comm]
    exact sub_le_iff_le_add.mp (le_abs_self _)
  intro hg B F hf
  refine negligible_of_le ?_ (negligible_ofReal_add (gap_transfer S hr hl B F hf) (hg B F hf))
  intro j
  apply ENNReal.ofReal_le_ofReal
  exact sub_le_iff_le_add.mp (le_abs_self _)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective
