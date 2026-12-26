import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointOrbitMass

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

def Thin (H : AddSubgroup (Offset)) (r : ℝ) :=
  ∀ p : Pairing k, 4 * Amplify.dim k ≤ p.left.card →
    ∀ c, r * mass k H p c < 1

def Obstruction (J R : Polynomial ℕ) (f : (Tr) → Bool) :=
  ∃ H : AddSubgroup (Offset),
    Sharp H (value k f (coarseUnit k) (rootRadius k)) (bits k) ∧
    Thin k H (((R.eval k : ℕ):ℝ)+1) ∧ Escapes k H ∧
    ∀ v, ∀ hv : boundary k H v, Works k H v f J hv

attribute [local irreducible] SliceScore.densityLoss avg value density genuineReject mass

theorem eventual_obstruction (hl : Hard dimension) (J R : Polynomial ℕ) :
    ∀ᶠ i in atTop, ∀ f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool,
      Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) →
      4 * (((R.eval i : ℕ):ℝ)+1) * SliceScore.densityLoss i f < 1 → Obstruction i J R f := by
  obtain ⟨ε,hε,h⟩ := Rectangle.upper hl J
  filter_upwards [Filter.eventually_ge_atTop 1,h,eventually_small (scaled (4*(R+1)) hε)]
    with i hk hu he
  intro f hf hd
  obtain ⟨H,hs⟩ := optimize (value i f (coarseUnit i) (rootRadius i)) _ (room i hk)
  have ha := hs.1
  rw [origin] at ha
  simp only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_ofNat,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at he
  have hr : 0 ≤ genuineReject i f (coarseUnit i) (rootRadius i) := by
    unfold genuineReject
    exact Finset.expect_nonneg fun _ _ ↦ Finset.expect_nonneg fun _ _ ↦
      Finset.expect_nonneg fun _ _ ↦ by unfold flag; split <;> norm_num
  have hy : 0 ≤ density f := by
    unfold density
    exact Finset.expect_nonneg fun _ _ ↦ by unfold flag; split <;> norm_num
  unfold SliceScore.densityLoss at hd
  have hb := arithmetic (by simp) hr hy hd he ha
  have ht (p : Pairing i) (hp : 4 * Amplify.dim i ≤ p.left.card) (c) :
      rate i p c (fun _ ↦ f) (coarseUnit i) (rootRadius i) ≤ density f + ε i := by
    simpa only [ideal,Finset.expect_const Finset.univ_nonempty] using
      hu p c (fun _ ↦ f) hp (fun _ ↦ hf)
  exact ⟨H,hs,fun p hp c ↦ hb.2 _ (mass_le i H f p c _ _ _ (ht p hp)),
    escape i H f hk _ _ _ hb.1 ht,fun v hv ↦ compiled i H v f hk J hf hs hv⟩

theorem thin_failure (hl : Hard dimension) (hn : ¬Circular) :
    ∃ J : Polynomial ℕ, ∀ R : Polynomial ℕ, ∃ᶠ i in atTop,
      ∃ f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool,
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) ∧
        4 * (((R.eval i : ℕ):ℝ)+1) * SliceScore.densityLoss i f < 1 ∧ Obstruction i J R f := by
  obtain ⟨J,hJ⟩ := Geometric.obstruction hl hn
  refine ⟨J,fun R ↦ ((hJ R).and_eventually (eventual_obstruction hl J R)).mono ?_⟩
  rintro i ⟨⟨f,hf,hd,_⟩,h⟩
  exact ⟨f,hf,hd,h f hf hd⟩

theorem circular_of_thin_bound (hl : Hard dimension)
    (h : ∀ J : Polynomial ℕ, ∃ R : Polynomial ℕ, ∀ᶠ i in atTop,
      ∀ f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool,
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) →
        4 * (((R.eval i : ℕ):ℝ)+1) * SliceScore.densityLoss i f < 1 → ¬ Obstruction i J R f) :
    Circular := by
  by_contra hn
  obtain ⟨J,hJ⟩ := thin_failure hl hn
  obtain ⟨R,hr⟩ := h J
  obtain ⟨i,⟨f,hf,hd,hu⟩,hi'⟩ := ((hJ R).and_eventually hr).exists
  exact hi' f hf hd hu

end Orbit
end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
