import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutGeometricPatch

/-! # Exact joint comparison and the event retaining all other rows -/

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




namespace Geometric

open Quarter (clique)
local notation "Rows" => ShortRows k D
local notation "w₀" => (width k - cutoff k)
local notation "Vertices" => Finset (Fin N)
local notation "Edges" => Finset (Edge k)
local notation "Random" => Coin w₀
local notation "Tape" => Edge k → Random
local notation "Offset" => Edge k → Z

noncomputable def mixed (U : Vertices) (f : (PairRows) → Bool) (d b : ℕ) (S : Edges) :=
  𝔼 w : Secret k, 𝔼 r : Tape, 𝔼 A : PairMasks, 𝔼 s : Secret k, 𝔼 x : Edge k → Fin (2*b+1),
    flag (f (both k U S w r s (coarseView k d A s (integerBox k b x))) = true)

theorem mixed_law (U : Vertices) (f : (PairRows) → Bool) (d b : ℕ) (S : Edges) :
    mixed k U f d b S =
      𝔼 w, 𝔼 r, outerCoarse k U (fun t _ ↦ joined k U S w r t)
        (fun _ ↦ f) d b := by
  unfold mixed outerCoarse
  conv_lhs =>
    arg 2; ext w; rw [Finset.expect_comm]
  conv_rhs =>
    arg 2; ext w; rw [Finset.expect_comm]
  conv_lhs => rw [Finset.expect_comm]
  conv_rhs => rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro A _
  conv_lhs => arg 2; ext w; rw [Finset.expect_comm]
  conv_rhs => arg 2; ext w; rw [Finset.expect_comm]
  conv_lhs => rw [Finset.expect_comm]
  conv_rhs => rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro s _
  symm
  apply Fintype.expect_equiv (Blur.Binary.flip k s)
  intro w
  apply Fintype.expect_equiv (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (inject k s)))
  intro r
  simp only [Equiv.ofBijective_apply,simulate]

omit [NeZero u] in
theorem clean (U : Vertices) (S : Edges) (w : Secret k) (hw : Quarter.clean k (clique k U \ S) w)
    (r : Tape) (s : Secret k) (X : PairRows) :
    both k U S w r s X = upperTranslate k X (noise k S 0 r) := by
  refine Prod.ext rfl ?_
  funext j
  by_cases hj : j ∈ S
  · simp [both,patch,hj]
  have he : Quarter.sample k (clique k U) (fun _ ↦ false) (pair k w) j = false := by
    by_cases ht : j ∈ clique k U
    · rcases hw j (Finset.mem_sdiff.mpr ⟨ht,hj⟩) with h|h <;> simp [Quarter.sample,pair,h]
    simp [Quarter.sample,ht]
  simp [both,patch,hj,upperTranslate,noise,Quarter.move,he,Quarter.change]

end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
