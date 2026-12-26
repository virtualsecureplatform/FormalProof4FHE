import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointOrbitCompiled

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

def Common (J : Polynomial ℕ) (f : (Tr) → Bool) :=
  ∃ H : AddSubgroup (Offset),
    Sharp H (value k f (coarseUnit k) (rootRadius k)) (bits k) ∧
    Escapes k H ∧ ∀ v, ∀ hv : boundary k H v, Works k H v f J hv

attribute [local irreducible] SliceScore.densityLoss avg value density genuineReject

theorem common_failure (hl : Hard dimension) (hn : ¬Circular) :
    ∃ J : Polynomial ℕ, ∃ᶠ i in atTop,
      ∃ f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool,
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) ∧
        SliceScore.densityLoss i f < 1/4 ∧ Common i J f := by
  obtain ⟨J,hJ⟩ := Joint.necessary hl hn
  obtain ⟨ε,hε,h⟩ := Rectangle.upper hl J
  refine ⟨J,(hJ.and_eventually ((Filter.eventually_ge_atTop 1).and
    (h.and (eventually_small (scaled 4 hε))))).mono ?_⟩
  rintro i ⟨⟨f,hf,hd,_⟩,hk,hu,he⟩
  obtain ⟨H,hs⟩ := optimize (value i f (coarseUnit i) (rootRadius i)) _ (room i hk)
  refine ⟨f,hf,hd,H,hs,?_,fun v hv ↦ compiled i H v f hk J hf hs hv⟩
  refine escape i H f hk (coarseUnit i) (rootRadius i) (density f + ε i) ?_ ?_
  · have ha := hs.1
    rw [origin] at ha
    unfold SliceScore.densityLoss at hd
    simp only [Polynomial.eval_ofNat,Nat.cast_ofNat] at he
    linarith only [ha,hd,he]
  intro p hp c
  simpa only [ideal,Finset.expect_const Finset.univ_nonempty] using
    hu p c (fun _ ↦ f) hp (fun _ ↦ hf)

theorem circular_of_common_bound (hl : Hard dimension)
    (h : ∀ J : Polynomial ℕ, ∀ᶠ i in atTop,
      ∀ f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool,
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) →
        SliceScore.densityLoss i f < 1/4 → ¬ Common i J f) : Circular := by
  by_contra hn
  obtain ⟨J,hJ⟩ := common_failure hl hn
  obtain ⟨i,⟨f,hf,hd,hu⟩,hi'⟩ := (hJ.and_eventually (h J)).exists
  exact hi' f hf hd hu

end Orbit
end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
