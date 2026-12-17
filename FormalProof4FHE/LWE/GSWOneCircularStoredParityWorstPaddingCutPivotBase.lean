import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutPivotAverage

/-! # Binary LWE bounds the comparison before any products are restored -/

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

local notation "Z" => ZMod (radixSize k)

local notation "D" => radixSize k

open Restriction Extrapolate
open Tangent.Clique.Direct.MaskCell.Block (Dimension.expand Dimension.prep)
open ProbeSpan (Order disclose)
local notation "M₀" => count k
local notation "Q₀" => modulus k
local notation "extBits" => Prediction.Bits (N-d)

open Disclosure.Selective.Counts (ticket_embed share share_lower)
open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (eventually_small scaled)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "BoxVec" => Fin (Fintype.card (Edge k)) → T

open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable {q : ℕ} [NeZero q]

variable {u : ℕ} [NeZero u]
local notation "PairMasks" => ShortMasks k u × ShortMasks k D
local notation "PairRows" => ShortRows k u × ShortRows k D

local notation "Tr" => ShortRows k (carryMod k) × ShortRows k D
local notation "Src" => carryWires k (carryMod k) (lowLength k) (upperLength k)



namespace Pivot

local notation "Ranking" => Edge k ≃ Fin (Fintype.card (Edge k))
variable (j : Edge k) (π : Edge k ≃ Fin (Fintype.card (Edge k)))


omit [NeZero u] in
theorem shift (z : Edge k → ℕ) (s : Secret k) (X : PairRows) :
    respond k (fun _ ↦ offsetTable k z) s X = slide k z X := by
  simp [respond,planValue,slide,changeUpper,offsetTable]

theorem start (f : (PairRows) → Bool) (d b : ℕ) :
    level k j π f d b 0 =
      affineAccept k (fun _ ↦ offsetTable k 0) f d b -
      affineAccept k (fun _ ↦ offsetTable k (Pi.single j 1)) f d b := by
  simp only [level,first,unitDifference,affineAccept,shift,slide_zero,id_eq,
    Finset.expect_sub_distrib]

theorem base_bound (hl : Hard dimension) (J : Polynomial ℕ) :
    ∀ᶠ i in atTop, ∀ (j : Edge i)
      (f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
      Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) →
      level i j (Fintype.equivFin _) f (coarseUnit i) (rootRadius i) 0 ≤ stepTolerance i / 8 := by
  obtain ⟨ε,hε,h⟩ := affine_pseudorandom hl 0 J
  filter_upwards [h,outer_small hε] with i hi' he
  intro l g hg
  have hh (z : Edge i → ℕ) := abs_le.mp (hi' (fun _ ↦ offsetTable i z) g
    (by rw [Polynomial.eval_zero]; exact flat_plan i _ _ _) hg)
  have hm : outerMargin i ≤ stepTolerance i / 16 := by
    unfold outerMargin
    have hp : (1:ℝ) ≤ upperLength i := by
      exact_mod_cast (show 1 ≤ upperLength i by unfold upperLength; omega)
    exact div_le_div_of_nonneg_left (by unfold stepTolerance; positivity)
      (by norm_num) (by linarith)
  rw [start]
  linarith only [(hh 0).2,(hh (Pi.single l 1)).1,he,hm]

end Pivot

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
