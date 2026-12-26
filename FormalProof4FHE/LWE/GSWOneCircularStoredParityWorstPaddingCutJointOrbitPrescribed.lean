import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointOrbitLoss

open Filter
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




namespace Geometric

open Quarter (clique)
local notation "Rows" => ShortRows k D
local notation "w₀" => (width k - cutoff k)
local notation "Vertices" => Finset (Fin N)
local notation "Edges" => Finset (Edge k)

namespace Rectangle

open Blur.Binary.Paired
local notation "Index" => Fin N × Fin N
local notation "Random" => Coin w₀
local notation "Tape" => (Index) → Random
local notation "Offset" => Edge k → Z
local notation "Mask" => Fin N → Z

local notation "Cells" => Finset (Index)
local notation "MatrixZ" => (Index) → Z

namespace Joint

namespace Orbit

variable (K : AddSubgroup (Edge k → ZMod (radixSize k)))
variable (f : ShortRows k (carryMod k) × ShortRows k (radixSize k) → Bool)

def Prescribed (J M R : Polynomial ℕ) :=
  let g := cover k K f
  let L := coverBudget M J
  Builds Src {g} (L.eval k) ∧ Stable k K g ∧
  4 * (((R.eval k : ℕ):ℝ)+1) * SliceScore.densityLoss k g < 1 ∧
  ∃ H : AddSubgroup (Offset), K ≤ H ∧
    Sharp H (value k g (coarseUnit k) (rootRadius k)) (bits k) ∧
    Thin k H (((R.eval k : ℕ):ℝ)+1) ∧ Escapes k H ∧
    ∀ v, ∀ hv : boundary k H v, Works k H v g L hv

attribute [local irreducible] SliceScore.densityLoss value

theorem prescribed_failure (hl : Hard dimension) (hn : ¬Circular) :
    ∃ J : Polynomial ℕ, ∀ M R : Polynomial ℕ, ∃ᶠ i in atTop,
      ∃ f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool,
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) ∧
        ∀ K : AddSubgroup (Edge i → ZMod (radixSize i)),
          Fintype.card K ≤ (capacity M).eval i → Prescribed i K f J M R := by
  obtain ⟨J,hJ⟩ := Geometric.obstruction hl hn
  refine ⟨J,fun M R ↦ ((hJ ((R+1)*capacity M)).and_eventually
    ((Filter.eventually_ge_atTop 1).and (eventual_obstruction hl (coverBudget M J) R))).mono ?_⟩
  rintro i ⟨⟨g,hg,hd,_⟩,hk,ho⟩
  refine ⟨g,hg,?_⟩
  intro U hu
  have ht := cover_cost i U g hk (capacity M) J hu hg
  have hx := loss_scale i U g M R hu hd
  obtain ⟨H,hs,hh,he,hw⟩ := ho _ ht hx
  have hf := stable_cover i U g
  exact ⟨ht,hf,hx,H,force i U _ H hk hf _ _ _ hs,hs,hh,he,hw⟩

theorem circular_of_prescribed_bound (hl : Hard dimension)
    (h : ∀ J : Polynomial ℕ, ∃ M R : Polynomial ℕ, ∀ᶠ i in atTop,
      ∀ g : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool,
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {g} (J.eval i) →
        ∃ U : AddSubgroup (Edge i → ZMod (radixSize i)),
          Fintype.card U ≤ (capacity M).eval i ∧ ¬ Prescribed i U g J M R) : Circular := by
  by_contra hn
  obtain ⟨J,hJ⟩ := prescribed_failure hl hn
  obtain ⟨M,R,hr⟩ := h J
  obtain ⟨i,⟨g,hg,hu⟩,hi'⟩ := ((hJ M R).and_eventually hr).exists
  obtain ⟨U,hc,ht⟩ := hi' g hg
  exact ht (hu U hc)

end Orbit
end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
