import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointOrbitPrescribed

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

/-! # Uniformly large offset groups and pointwise invariance of the entire decoder -/

def Robust (L R M : Polynomial ℕ) (f : (Tr) → Bool) :=
  ∃ K H : AddSubgroup (Offset), M.eval k < Fintype.card K ∧ K ≤ H ∧
    M.eval k < Fintype.card H ∧ Stable k K f ∧
    Sharp H (value k f (coarseUnit k) (rootRadius k)) (bits k) ∧
    Thin k H (((R.eval k : ℕ):ℝ)+1) ∧ Escapes k H ∧
    ∀ v, ∀ hv : boundary k H v, Works k H v f L hv ∧
      ∀ (z : Seeds k (widthOfList k)) g X a, a ∈ K →
        readers k (widthOfList k) v 0 z.1 f z.2 g (upperTranslate k X a) =
        readers k (widthOfList k) v 0 z.1 f z.2 g X

attribute [local irreducible] SliceScore.densityLoss value

theorem robust_failure (hl : Hard dimension) (hn : ¬Circular) (M : Polynomial ℕ) :
    ∃ L : Polynomial ℕ, ∀ R : Polynomial ℕ, ∃ᶠ i in atTop,
      ∃ f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool,
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (L.eval i) ∧
        4 * (((R.eval i : ℕ):ℝ)+1) * SliceScore.densityLoss i f < 1 ∧ Robust i L R M f := by
  obtain ⟨J,hJ⟩ := prescribed_failure hl hn
  refine ⟨coverBudget M J,fun R ↦ ((hJ M R).and_eventually (available_large M)).mono ?_⟩
  rintro i ⟨⟨f,_,hf⟩,K,hk,hu⟩
  obtain ⟨hg,hs,hd,H,hkh,ha,ht,he,hw⟩ := hf K hu
  have hc : Fintype.card K ≤ Fintype.card H :=
    Fintype.card_le_of_injective (fun x : K ↦ (⟨x.val,hkh x.property⟩ : H))
      (by intro x y h; exact Subtype.ext (congrArg (fun z : H ↦ z.val) h))
  exact ⟨cover i K f,hg,hd,K,H,hk,hkh,hk.trans_le hc,hs,ha,ht,he,
    fun v hv ↦ ⟨hw v hv,stable_reader i K _ hs v _⟩⟩

theorem circular_of_robust_bound (hl : Hard dimension) (M : Polynomial ℕ)
    (h : ∀ L : Polynomial ℕ, ∃ R : Polynomial ℕ, ∀ᶠ i in atTop,
      ∀ f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool,
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (L.eval i) →
        4 * (((R.eval i : ℕ):ℝ)+1) * SliceScore.densityLoss i f < 1 → ¬ Robust i L R M f) :
    Circular := by
  by_contra hn
  obtain ⟨L,hL⟩ := robust_failure hl hn M
  obtain ⟨R,hr⟩ := h L
  obtain ⟨i,⟨f,hf,hd,hu⟩,hi'⟩ := ((hL R).and_eventually hr).exists
  exact hi' f hf hd hu

end Orbit
end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
