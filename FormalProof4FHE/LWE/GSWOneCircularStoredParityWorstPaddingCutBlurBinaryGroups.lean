import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutBlurBinaryCover

/-! # A common test must respond to almost every group -/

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




namespace Blur.Binary

local notation "High" => ShortMasks k D
local notation "Rows" => ShortRows k D
local notation "Vec" => Fin m → Z

variable (a : Layout k m) (U : Finset (Fin (dimension k)))

def responsive (f : (Tr) → Bool) (j : Fin N) :=
  ∃ B : Finset (Fin N), B.card < 4 * Amplify.dim k ∧ j ∉ B ∧ insert j B ⊆ a.U ∧
    1/((4 * Amplify.dim k : ℕ) : ℝ) < gain k a f (coarseUnit k) (rootRadius k) B j

noncomputable def quietGroups (f : (Tr) → Bool) :=
  a.U.filter (fun j ↦ ¬ responsive k a f j)

attribute [local irreducible] gain SliceScore.densityLoss

theorem many_groups (hl : Hard dimension) (hn : ¬Circular) :
    ∃ J : Polynomial ℕ, ∃ᶠ i in atTop,
      ∃ f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool,
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) ∧
        SliceScore.densityLoss i f < 1/4 ∧
        ∀ (m : ℕ) (a : Layout i m), (quietGroups i a f).card < 4 * Amplify.dim i := by
  obtain ⟨J,hJ⟩ := early_obstruction hl hn
  refine ⟨J,hJ.mono ?_⟩
  rintro i ⟨f,hf,ht,hh⟩
  refine ⟨f,hf,ht,fun m a ↦ ?_⟩
  by_contra! hc
  obtain ⟨S,hs,he⟩ := Finset.exists_subset_card_eq hc
  have hu : S ⊆ a.U := fun j hj ↦ (Finset.mem_filter.mp (hs hj)).1
  obtain ⟨B,j,hj,hb,hg⟩ := hh m a S hu he
  have hm := Finset.card_le_card hb
  rw [Finset.card_insert_of_notMem hj,he] at hm
  rw [he] at hg
  exact (Finset.mem_filter.mp (hs (hb (Finset.mem_insert_self _ _)))).2
    ⟨B,hm,hj,hb.trans hu,hg⟩

end Blur.Binary

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
