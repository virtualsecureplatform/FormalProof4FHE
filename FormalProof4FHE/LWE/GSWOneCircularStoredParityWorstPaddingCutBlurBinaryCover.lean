import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutBlurBinaryLate

/-! # Security from one small family of early mask increments -/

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

def Early (f : (Tr) → Bool) (S : Finset (Fin N)) :=
  ∀ (B : Finset (Fin N)) (i : Fin N), i ∉ B → insert i B ⊆ S →
    gain k a f (coarseUnit k) (rootRadius k) B i ≤ 1/(S.card:ℝ)

def EarlyStable : Prop :=
  ∀ J : Polynomial ℕ, ∀ᶠ i in atTop,
    ∀ f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool,
      Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) →
      SliceScore.densityLoss i f < 1/4 →
      ∃ (m : ℕ) (a : Layout i m) (S : Finset (Fin (dimension i))),
        S ⊆ a.U ∧ S.card = 4 * Amplify.dim i ∧ Early i a f S

theorem early_bound (f : (Tr) → Bool) (S : Finset (Fin N)) (h : Early k a f S) (δ : ℝ)
    (ht : progress k a f (coarseUnit k) (rootRadius k) S ≤ density f + δ) :
    1/2 ≤ SliceScore.densityLoss k f + δ := by
  have hh := walk k a f (coarseUnit k) (rootRadius k) S _ h
  rw [start] at hh
  have hb : (S.card:ℝ) * (1/(S.card:ℝ)) ≤ 1 := by
    by_cases hp : S.card = 0
    · simp [hp]
    rw [mul_div_cancel₀ _ (by exact_mod_cast hp)]
  unfold SliceScore.densityLoss
  linarith only [hb,hh,ht]

attribute [local irreducible] SliceScore.densityLoss density genuineReject progress in
theorem circular_of_early (hl : Hard dimension) (hs : EarlyStable) : Circular := by
  apply circular_of_weak_density hl
  intro J
  obtain ⟨ε,hε,h⟩ := restricted_upper hl J
  refine ⟨4,?_⟩
  filter_upwards [h,hs J,eventually_small (scaled 4 hε)] with i hi' hh he
  intro f hf
  simp only [Polynomial.eval_ofNat,Nat.cast_ofNat] at he ⊢
  rw [← SliceScore.densityLoss]
  by_contra! hn
  obtain ⟨m,a,S,hs,hc,hq⟩ := hh f hf (by linarith only [hn])
  have ht := hi' m a S f hs hc.ge hf
  linarith only [hn,he,early_bound i a f S hq _ ht]

theorem early_obstruction (hl : Hard dimension) (hn : ¬Circular) :
    ∃ J : Polynomial ℕ, ∃ᶠ i in atTop,
      ∃ f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool,
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) ∧
        SliceScore.densityLoss i f < 1/4 ∧
        ∀ (m : ℕ) (a : Layout i m) (S : Finset (Fin (dimension i))),
          S ⊆ a.U → S.card = 4 * Amplify.dim i →
          ∃ B : Finset (Fin (dimension i)), ∃ j, j ∉ B ∧ insert j B ⊆ S ∧
            1/(S.card:ℝ) < gain i a f (coarseUnit i) (rootRadius i) B j := by
  have h : ¬EarlyStable := fun hs ↦ hn (circular_of_early hl hs)
  unfold EarlyStable Early at h
  push Not at h
  exact h

end Blur.Binary

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
