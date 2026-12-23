import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixPlantBinding

/-! # Circular security and verification from a rounded public prefix -/

open OracleComp Matrix FormalProof4FHE.LWE
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Triangle.FreeMask.Extract (size shift binary_cost)
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Lossy (check noise small flood)

variable (k : ℕ)
local notation "N" => dimension k
local notation "D" => size k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Table k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "err" => ProbComp.sampleIID M (fresh k)
local notation "sig" => signal (native k) (publicSamples k)
attribute [local instance] response_dim
open Correction.Affine.Rigidity.Public.Rows.Projection
open Correction.Affine.Rigidity.Public (swap)
open GSWMixedStoredView TFHE.NoiseBounds
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Elimination
open LeftoverHash

variable (f : Guess k) (s : Secret k) (A : Table k) (b : Body k) (W : Columns k)
variable (P : Polynomial ℕ)

theorem check_le_recover (hk : 2 * checkRadius k ≤ Approx.tolerance k)
    (h : ∀ u Y d, plantedRisk k f u Y d ≤ plantedRisk k f s A b) :
    checkRate k f ≤ recoverRate k f + plantedRisk k f s A b := by
  rw [checkRate,recoverRate,← expectation_const ($ᵗ Secret k) (plantedRisk k f s A b),
    ← expectation_add]
  apply Span.mono_E
  intro t
  rw [← expectation_const err (plantedRisk k f s A b),← expectation_add]
  apply prefix_mono
  intro e he
  rw [plant_mean,plant_mean k (fun X ↦ if onActual k f t X e = t then (1:ℝ) else 0),
    ← expectation_const ($ᵗ AType) (plantedRisk k f s A b),← expectation_add]
  apply Span.mono_E
  intro X
  refine le_trans ?_ (add_le_add le_rfl ((false_positive k f t X e hk he).trans (h t X e)))
  rw [← expectation_add]
  apply Span.mono_E
  intro V
  unfold onPlant
  split_ifs <;> grind

theorem circular_iff_public_digits (hl : Hard depth) :
    Circular ↔ ∀ (B : Polynomial ℕ) (F : ∀ j, Guess j),
      (∀ j, Fits j (F j) (B.eval j)) →
      negligible (fun j ↦ ENNReal.ofReal (checkRate j (F j))) := by
  rw [StoredParity.Circuit.circular_iff_oneWay
    (Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension depth_le hl)]
  constructor
  · intro hc B F hf
    choose S X e he using fun j ↦ risk_max j (F j)
    refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
      (hc B F hf) (risk_small B hl F hf S X e))
    filter_upwards [public_margin] with j hj
    apply ENNReal.ofReal_le_ofReal
    rw [← recover_eq j F]
    exact check_le_recover j (F j) (S j) (X j) (e j) hj (he j)
  intro hc B F hf
  refine negligible_of_le ?_ (hc B F hf)
  intro j
  apply ENNReal.ofReal_le_ofReal
  rw [← recover_eq j F]
  exact recover_le_check j (F j)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
