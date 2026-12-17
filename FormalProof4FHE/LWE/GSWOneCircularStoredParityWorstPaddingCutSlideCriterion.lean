import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSlideWalk

/-! # Reduction of circular security to a single high-body increment -/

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

noncomputable def stepTolerance (k : ℕ) : ℝ :=
  1 / (4 * (((Fintype.card (Edge k) * (2*(2*Fintype.card (Edge k))) : ℕ) : ℝ) + 1))

def UnitStable : Prop :=
  ∀ J : Polynomial ℕ, ∀ᶠ i in atTop,
    ∀ (f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool) (j : Edge i),
      Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) →
      genuineYes i f (coarseUnit i) (rootRadius i) ≤
        genuineYes i (f ∘ slide i (Pi.single j 1)) (coarseUnit i) (rootRadius i) +
          stepTolerance i

theorem slide_gates (hk : 1 ≤ k) (J : Polynomial ℕ) (f : (Tr) → Bool)
    (hf : Builds Src {f} (J.eval k)) (z : Offsets) :
    Builds Src {f ∘ slide k z} ((planBudget 0+J).eval k) := by
  have hr : radixSize k = 2^(upperLength k) := by
    unfold Disclosure.Selective.Counts.radixSize
    rw [Disclosure.Selective.Counts.high_width k hk]
    rfl
  have hp := plan_gates k (lowLength k) hr (u := carryMod k)
    (fun _ ↦ offsetTable k z) 0 (by rw [Polynomial.eval_zero]; exact flat_plan k _ _ _)
  rw [Polynomial.eval_add]
  simpa only [pull,Set.image_singleton,slide] using!
    hp.series (hf.subst (slide k z))

theorem slide_cost : (((E₀ * (2*(2*E₀)) : ℕ) : ℝ)*stepTolerance k) ≤ 1/4 := by
  let x := ((E₀ * (2*(2*E₀)) : ℕ) : ℝ)
  have hx : 0 ≤ x := by unfold x; positivity
  change x * (1/(4*(x+1))) ≤ 1/4
  field_simp
  linarith

theorem weak_density_of_unit_stable (hl : Hard dimension) (hs : UnitStable) :
    WeakDensity := by
  intro J
  obtain ⟨ε,hε,h⟩ := affine_pseudorandom hl 0 J
  refine ⟨4,?_⟩
  filter_upwards [h,hs (planBudget 0+J),eventually_small (scaled 8 hε),
    eventually_ge_atTop 1] with i hi' ht he hk
  intro f hf
  have hc (z : Edge i → ℕ) :
      affineAccept i (fun _ ↦ offsetTable i z) f (coarseUnit i) (rootRadius i) ≤
        density f + ε i := by
    have hu := (abs_le.mp (hi' (fun _ ↦ offsetTable i z) f
      (by rw [Polynomial.eval_zero]; exact flat_plan i _ _ _) hf)).2
    linarith only [hu]
  have hh := slide_bound i f _ _ _ le_rfl _ (stepTolerance i)
    (by unfold stepTolerance; positivity) hc
    (fun z j ↦ ht _ j (slide_gates i hk J f hf z))
  have hn : 0 ≤ genuineReject i f (coarseUnit i) (rootRadius i) := by
    unfold genuineReject
    refine Finset.expect_nonneg fun _ _ ↦ Finset.expect_nonneg fun _ _ ↦
      Finset.expect_nonneg fun _ _ ↦ ?_
    unfold flag
    split <;> norm_num
  rw [yes_eq] at hh
  simp only [Polynomial.eval_ofNat,Nat.cast_ofNat] at he ⊢
  linarith only [hh,hn,he,slide_cost i]

theorem circular_of_unit_stable (hl : Hard dimension) (hs : UnitStable) : Circular :=
  circular_of_weak_density hl (weak_density_of_unit_stable hl hs)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
