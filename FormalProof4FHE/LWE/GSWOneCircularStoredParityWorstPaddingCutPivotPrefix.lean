import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutPivotGraphBound

/-! # Exact simulation at every intermediate public prefix -/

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

set_option maxHeartbeats 500000 in
omit [NeZero u] in
theorem partial_shift (r : ℕ) (s : Secret k) (z : Tape) (X : PairRows) :
    expose k j π r z (trimmed k (pairEnds k j) s X) =
      upperTranslate k (view k j π r s X) (hide k j π r (z + products k j s)) := by
  refine Prod.ext rfl ?_
  funext l
  rcases lt_or_ge (π l).val r with he | he
  · have hr := not_le.mpr he
    by_cases hh : touchesPins k (pairEnds k j) l <;> simp [hh,expose,upperTranslate,trimmed,bumpBody,hide,products,othersPattern,
      view,graphView,keep,hr,he]
  · have hr := not_lt.mpr he
    by_cases hh : touchesPins k (pairEnds k j) l <;>
      simp [expose,upperTranslate,trimmed,bumpBody,hide,products,othersPattern,hh,
        view,graphView,keep,hr,he,add_assoc]
    rw [add_comm (z l)]

omit [NeZero u] in
theorem partial_mean (r : ℕ) (s : Secret k) (X : PairRows) :
    (𝔼 z : Tape, readout k j π f r z (trimmed k (pairEnds k j) s X)) =
      𝔼 z : Tape, unitDifference k j f (upperTranslate k (view k j π r s X) (hide k j π r z)) := by
  exact Fintype.expect_equiv (Equiv.addRight (products k j s)) _ _
    (fun z ↦ congrArg (unitDifference k j f) (partial_shift k j π r s z X))

theorem prefix_mean (r : ℕ) :
    visible k j π f d b r = 𝔼 z : Tape,
      (accept k f d b (keep k j π r) (hide k j π r z) -
       accept k f d b (keep k j π r) (hide k j π r z + Pi.single j 1)) := by
  simp only [visible,partial_mean,unitDifference,slide_vec,accept,view,
    ← Finset.expect_sub_distrib]
  simp_rw [Finset.expect_comm (Finset.univ : Finset (Tape)) (Finset.univ : Finset (PairMasks)),
    Finset.expect_comm (Finset.univ : Finset (Tape)) (Finset.univ : Finset (Secret k)),
    Finset.expect_comm (Finset.univ : Finset (Tape)) (Finset.univ : Finset (Edge k → Fin (2*b+1)))]

end Pivot

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
