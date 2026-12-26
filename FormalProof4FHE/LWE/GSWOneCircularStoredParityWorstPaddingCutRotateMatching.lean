import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutRotateCommon

/-! # Averaging the same-target public comparison over a matching -/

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


local notation "High" => ShortMasks k D
local notation "Scores" => (PairRows) → ℝ


local notation "Table" => ShortRows k D
local notation "Edges" => Finset (Edge k)

noncomputable def commonDifference (L : Edges) (Y : Table) (v : Secret k)
    (g : (Tr) → Bool) (B : Edges) :=
  𝔼 A : ShortMasks k (carryMod k) × ShortMasks k D, 𝔼 s : Secret k,
    𝔼 x : Edge k → Fin (2*rootRadius k+1), 𝔼 l ∈ B,
      maskDifference k l (fun X ↦ flag (g X = trialEven k s v))
        (mixedView k L Y s (coarseView k (coarseUnit k) A s
          (integerBox k (rootRadius k) x)))

theorem common_average (L : Edges) (Y : Table) (v : Secret k) (g : (Tr) → Bool) (B : Edges) :
    commonDifference k L Y v g B = 𝔼 l ∈ B, graphDifference k L Y v g l := by
  unfold graphDifference commonDifference
  simp_rw [Finset.expect_comm B (Finset.univ : Finset (ShortMasks k (carryMod k) × ShortMasks k D)),
    Finset.expect_comm B (Finset.univ : Finset (Secret k)),
    Finset.expect_comm B (Finset.univ : Finset (Edge k → Fin (2*rootRadius k+1)))]

theorem common_matching (j : Edge k) (L : Edges) (Y : Table) (v : Secret k)
    (g : (Tr) → Bool) (hc : CriticalGraph k j v g L Y)
    (m : ℕ) (U : Finset (Fin N)) (hv : outerProbe k U v)
    (hu : hiddenSize k + 2*m ≤ U.card) :
    ∃ B ⊆ L, B.card = m + 1 ∧ (∀ l ∈ B, insidePair k U l) ∧
      (∀ l ∈ B, ∀ r ∈ B, l ≠ r → separateEdges k l r) ∧
      edgePrice k ≤ commonDifference k L Y v g B := by
  obtain ⟨B,hB,hc',hi,hd⟩ := covered_matching k L v hc.2.1 m U hv hu
  refine ⟨B,hB,hc',hi,hd,?_⟩
  have hn : B.Nonempty := Finset.card_pos.mp (by omega)
  rw [common_average,← Finset.expect_const hn (edgePrice k)]
  exact Finset.expect_le_expect fun l hl ↦ critical_difference k j L Y v g hc l (hB hl)

attribute [local irreducible] strideHit mixedHit commonDifference

theorem circular_of_common_difference (hl : Hard dimension)
    (h : ∀ J : Polynomial ℕ, ∀ᶠ i in atTop, ∀ j : Edge i, ∃ v : Secret i,
      ∀ (g : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool)
        (L : Finset (Edge i)) (Y : ShortRows i (radixSize i)),
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {g} (J.eval i) →
        strideThreshold i < strideHit i j (bitWeights i v) g (coarseUnit i) (rootRadius i) →
        L ⊆ freeEdges i j → coversParity i L v →
        1/2 + outerMargin i < mixedHit i L Y v g →
        ∃ B ⊆ L, B.Nonempty ∧ commonDifference i L Y v g B < edgePrice i) :
    Circular := by
  by_contra hn
  obtain ⟨J,hJ⟩ := critical_obstruction hl hn
  obtain ⟨i,⟨j,hj⟩,hi⟩ := (hJ.and_eventually (h J)).exists
  obtain ⟨v,hv⟩ := hi j
  obtain ⟨g,hg,ht,L,Y,hc⟩ := hj v
  obtain ⟨B,hB,hn',hd⟩ := hv g L Y hg ht hc.1 hc.2.1 hc.2.2.1
  apply hd.not_ge
  rw [common_average,← Finset.expect_const hn' (edgePrice i)]
  exact Finset.expect_le_expect fun l hl ↦ critical_difference i j L Y v g hc l (hB hl)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
