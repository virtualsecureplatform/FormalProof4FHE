import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutPivotErase

/-! # Binary LWE controls the public experiment with every disjoint body hidden -/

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


local notation "Tape" => Edge k → Z
variable (f : ShortRows k u × ShortRows k (radixSize k) → Bool) (d b : ℕ)

theorem start_visible :
    visible k j π f d b 0 = 𝔼 z : Tape,
      (affineAccept k (addPlan k (hide k j π 0 z)) f d b -
       affineAccept k (addPlan k (hide k j π 0 z + Pi.single j 1)) f d b) := by
  simp only [visible,erase,unitDifference,slide_vec,affineAccept,add_plan,
    ← Finset.expect_sub_distrib]
  simp_rw [Finset.expect_comm (Finset.univ : Finset (Tape)) (Finset.univ : Finset (PairMasks)),
    Finset.expect_comm (Finset.univ : Finset (Tape)) (Finset.univ : Finset (Secret k)),
    Finset.expect_comm (Finset.univ : Finset (Tape)) (Finset.univ : Finset (Edge k → Fin (2*b+1)))]
theorem visible_bound (hl : Hard dimension) (J : Polynomial ℕ) :
    ∀ᶠ i in atTop, ∀ (j : Edge i)
      (f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
      Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) →
      ∀ σ : Edge i ≃ Fin (Fintype.card (Edge i)), visible i j σ f (coarseUnit i) (rootRadius i) 0 ≤ stepTolerance i / 8 := by
  obtain ⟨ε,hε,h⟩ := affine_pseudorandom hl 0 J
  filter_upwards [h,outer_small hε] with i hi' he
  intro l g hg σ
  have hh (z : Edge i → ZMod (radixSize i)) := abs_le.mp (hi' (addPlan i z) g
    (by rw [Polynomial.eval_zero]; exact flat_plan i _ _ _) hg)
  have hm : outerMargin i ≤ stepTolerance i / 16 := by
    unfold outerMargin
    have hp : (1:ℝ) ≤ upperLength i := by
      exact_mod_cast (show 1 ≤ upperLength i by unfold upperLength; omega)
    exact div_le_div_of_nonneg_left (by unfold stepTolerance; positivity)
      (by norm_num) (by linarith)
  rw [start_visible]
  apply Finset.expect_le Finset.univ_nonempty
  intro z _
  linarith only [(hh (hide i l σ 0 z)).2,(hh (hide i l σ 0 z + Pi.single l 1)).1,he,hm]

end Pivot

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
