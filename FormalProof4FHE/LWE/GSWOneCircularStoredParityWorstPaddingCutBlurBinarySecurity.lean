import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutBlurBinaryDrop

/-! # Circular security from a bound on single-group unit shifts -/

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

def Quiet (f : (Tr) → Bool) :=
  ∀ (B : Finset (Fin N)) (i : Fin N), i ∉ B → insert i B ⊆ a.U →
    gain k a f (coarseUnit k) (rootRadius k) B i ≤ 1/(a.U.card:ℝ)

def Stable : Prop :=
  ∀ J : Polynomial ℕ, ∀ᶠ i in atTop,
    ∀ f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool,
      Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) →
      SliceScore.densityLoss i f < 1/4 →
      ∃ P : Finset (Fin (dimension i)), 4 * Amplify.dim i ≤ P.card ∧
        Quiet i (canonical i P) f

theorem quiet_bound (f : (Tr) → Bool) (h : Quiet k a f) (δ : ℝ)
    (ht : rate k a (fun _ ↦ f) (coarseUnit k) (rootRadius k) ≤ density f + δ) :
    1/2 ≤ SliceScore.densityLoss k f + δ := by
  have hh := walk k a f (coarseUnit k) (rootRadius k) a.U _ h
  rw [start,finish] at hh
  have hb : (a.U.card:ℝ) * (1/(a.U.card:ℝ)) ≤ 1 := by
    by_cases hp : a.U.card = 0
    · simp [hp]
    rw [mul_div_cancel₀ _ (by exact_mod_cast hp)]
  unfold SliceScore.densityLoss
  linarith only [hb,hh,ht]

attribute [local irreducible] SliceScore.densityLoss density genuineReject rate in
theorem circular_of_stable (hl : Hard dimension) (hs : Stable) : Circular := by
  apply circular_of_weak_density hl
  intro J
  obtain ⟨ε,hε,h⟩ := upper hl J
  refine ⟨4,?_⟩
  filter_upwards [h,hs J,eventually_small (scaled 4 hε)] with i hi' hh he
  intro f hf
  simp only [Polynomial.eval_ofNat,Nat.cast_ofNat] at he ⊢
  rw [← SliceScore.densityLoss]
  by_contra! hn
  obtain ⟨P,hp,hq⟩ := hh f hf (by linarith only [hn])
  have ht := hi' _ (canonical i P) (fun _ ↦ f) hp (fun _ ↦ hf)
  simp only [outerDensity,Finset.expect_const Finset.univ_nonempty] at ht
  linarith only [hn,he,quiet_bound i (canonical i P) f hq _ ht]

theorem obstruction (hl : Hard dimension) (hn : ¬Circular) :
    ∃ J : Polynomial ℕ, ∃ᶠ i in atTop,
      ∃ f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool,
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) ∧
        SliceScore.densityLoss i f < 1/4 ∧
        ∀ P : Finset (Fin (dimension i)), 4 * Amplify.dim i ≤ P.card →
          ∃ B : Finset (Fin (dimension i)), ∃ j, j ∉ B ∧ insert j B ⊆ P ∧
            1/(P.card:ℝ) < gain i (canonical i P) f (coarseUnit i) (rootRadius i) B j := by
  have h : ¬Stable := fun hs ↦ hn (circular_of_stable hl hs)
  unfold Stable Quiet at h
  push Not at h
  exact h

end Blur.Binary

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
