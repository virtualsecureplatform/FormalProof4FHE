import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutPenaltyRow

/-! # Public increments and the two endpoint parities -/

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


local notation "Table" => ShortRows k D
local notation "Edges" => Finset (Edge k)

noncomputable def fixedHit (L : Edges) (Y : Table) (v : Secret k) (g : (Tr) → Bool)
    (l : Edge k) (c both : Bool) :=
  𝔼 A : ShortMasks k (carryMod k) × ShortMasks k D, 𝔼 s : Secret k,
    𝔼 x : Edge k → Fin (2*rootRadius k+1),
      flag (g (fixedView k L Y l s (coarseView k (coarseUnit k) A s
        (integerBox k (rootRadius k) x)) c) = extraParity k v l both s)

noncomputable def fixedGap (L : Edges) (Y : Table) (v : Secret k) (g : (Tr) → Bool)
    (l : Edge k) (both : Bool) :=
  fixedHit k L Y v g l false both - fixedHit k L Y v g l true both

theorem fixed_identity (L : Edges) (Y : Table) (v : Secret k) (g : (Tr) → Bool)
    (l : Edge k) (hl : l ∈ L) :
    fixedGap k L Y v g l false - fixedGap k L Y v g l true =
      2 * ((mixedHit k L Y v g - mixedHit k (L \ {l}) (Function.update Y l 0) v g) +
        (mixedHit k L Y v g - mixedHit k (L \ {l})
          (Function.update Y l (Pi.single l.val.1 (-1),0)) v g)) := by
  simp only [fixedGap,fixedHit,mixedHit,← Finset.expect_sub_distrib,
    ← Finset.expect_add_distrib,Finset.mul_expect]
  apply Finset.expect_congr rfl
  intro A _
  apply Finset.expect_congr rfl
  intro s _
  apply Finset.expect_congr rfl
  intro x _
  exact row_difference k L Y l hl s _ v g

private theorem gap_arithmetic {p x y t a b : ℝ}
    (he : x - y = 2 * ((t-a) + (t-b))) (ha : p ≤ t-a) (hb : p ≤ t-b) :
    2*p ≤ x ∨ y ≤ -(2*p) := by
  by_cases h : 2*p ≤ x
  · exact Or.inl h
  right
  linarith

theorem fixed_large (L : Edges) (Y : Table) (v : Secret k) (g : (Tr) → Bool)
    (hc : charges k L Y v g) (l : Edge k) (hl : l ∈ L) :
    2 * edgePrice k ≤ fixedGap k L Y v g l false ∨
      fixedGap k L Y v g l true ≤ -(2 * edgePrice k) := by
  have h := hc {l} (Finset.singleton_subset_iff.mpr hl)
  rw [Finset.card_singleton,Nat.cast_one,mul_one] at h
  exact gap_arithmetic (fixed_identity k L Y v g l hl) (h _) (h _)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
