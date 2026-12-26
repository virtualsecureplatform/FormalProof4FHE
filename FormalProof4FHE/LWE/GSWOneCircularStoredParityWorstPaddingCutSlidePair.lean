import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSlideIdentity

/-! # A single challenge on a pair with all incident products removed -/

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

local notation "Offsets" => Edge k → ℕ

def pairEnds (j : Edge k) : Fin 2 → Fin N := fun a ↦ if a = 0 then j.val.1 else j.val.2

theorem pair_touches (j l : Edge k) :
    touchesPins k (pairEnds k j) l ↔
      (j.val.1 = l.val.1 ∨ j.val.2 = l.val.1) ∨
      (j.val.1 = l.val.2 ∨ j.val.2 = l.val.2) := by
  simp [touchesPins,pairEnds,Fin.exists_fin_two]

omit [NeZero u] in
theorem trim_incident (j l : Edge k) (h : touchesPins k (pairEnds k j) l)
    (d : ℕ) (A : PairMasks) (s : Secret k) (e : Edge k → ℤ) :
    ((trimmed k (pairEnds k j) s (coarseView k d A s e)).2 l).2 =
      ((plainSum k (A.2 l) s + coarseSum k d (A.1 l) s / (u:ℤ) : ℤ) : Z) := by
  cases ha : s l.val.1 <;> cases hb : s l.val.2 <;>
    simp [trimmed,othersPattern,h,bumpBody,upperTranslate,deletePair,coarseView,
      productBit,binaryEmbed,ha,hb]
  abel

def PairStable : Prop :=
  ∀ J : Polynomial ℕ, ∀ᶠ i in atTop,
    ∀ (j : Edge i) (f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
      Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) →
      trimGap i (pairEnds i j) j f (coarseUnit i) (rootRadius i) ≤ stepTolerance i / 4

theorem unit_of_pair_stable (hs : PairStable) : UnitStable := by
  intro J
  filter_upwards [hs (planBudget 0 + J),eventually_ge_atTop 1] with i hi' hk
  intro f j hf
  apply trim_transfer i hk (pairEnds i j) j J f hf
  intro g hg
  norm_num
  exact hi' j g hg

theorem circular_of_pair_stable (hl : Hard dimension) (hs : PairStable) : Circular :=
  circular_of_unit_stable hl (unit_of_pair_stable hs)

attribute [local irreducible] trimGap in
theorem pair_obstruction (hl : Hard dimension) (hn : ¬Circular) :
    ∃ J : Polynomial ℕ, ∃ᶠ i in atTop, ∃ (j : Edge i)
      (f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
      Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) ∧
      stepTolerance i / 4 < trimGap i (pairEnds i j) j f (coarseUnit i) (rootRadius i) := by
  have hh : ¬PairStable := fun h ↦ hn (circular_of_pair_stable hl h)
  unfold PairStable at hh
  obtain ⟨J,hJ⟩ := not_forall.mp hh
  refine ⟨J,fun he ↦ hJ (he.mono ?_)⟩
  intro i hi' j f hf
  exact le_of_not_gt fun h ↦ hi' ⟨j,f,hf,h⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
