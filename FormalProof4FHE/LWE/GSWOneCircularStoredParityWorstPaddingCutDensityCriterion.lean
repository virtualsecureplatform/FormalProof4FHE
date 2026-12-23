import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutDensityAffine

/-! # Replacing adaptive affine comparison by a uniform acceptance probability -/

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

def WeakDensity : Prop :=
  ∀ J : Polynomial ℕ, ∃ R : Polynomial ℕ, ∀ᶠ i in atTop,
    ∀ f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool,
      Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) →
      1 ≤ ((R.eval i : ℕ):ℝ) *
        (genuineReject i f (coarseUnit i) (rootRadius i) + density f)

private theorem slack_twice {i : ℕ} (R : Polynomial ℕ) {x y ε : ℝ}
    (he : ((((2*R).eval i) : ℕ):ℝ)*ε < 1) (h : 1 ≤ ((R.eval i : ℕ):ℝ) * x)
    (ht : x - y ≤ ε) : 1 ≤ ((((2*R).eval i) : ℕ):ℝ)*y := by
  simp only [Polynomial.eval_mul,Polynomial.eval_ofNat,Nat.cast_mul,Nat.cast_ofNat] at he ⊢
  have hh := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) (R.eval i))
  linarith only [hh,h,he]

omit [NeZero u] in
theorem flat_plan (l r : ℕ) (Y : ShortRows k D) :
    PlanSize k (u := u) l r 0 (fun _ ↦ Y) :=
  ⟨fun j i ↦ Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.constant ((Y j).1 i),
    fun j ↦ Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.constant ((Y j).2)⟩

theorem weak_affine_iff_density (hl : Hard dimension) :
    WeakAffineDecision ↔ WeakDensity := by
  constructor
  · intro h J
    obtain ⟨K,R,hR⟩ := h J
    obtain ⟨ε,hε,hs⟩ := affine_pseudorandom hl K J
    refine ⟨2*R,?_⟩
    filter_upwards [hR,hs,eventually_small (scaled (2*R) hε)] with i hi' ht he
    intro f hf
    obtain ⟨P,hp,hx⟩ := hi' f hf
    apply slack_twice R he hx
    exact (show _ ≤ _ from by
      rw [add_sub_add_left_eq_sub]
      exact (abs_le.mp (ht P f hp hf)).2)
  intro h J
  obtain ⟨R,hR⟩ := h J
  obtain ⟨ε,hε,hs⟩ := affine_pseudorandom hl 0 J
  refine ⟨0,2*R,?_⟩
  filter_upwards [hR,hs,eventually_small (scaled (2*R) hε)] with i hi' ht he
  intro f hf
  have hp : PlanSize i (u := carryMod i) (lowLength i) (upperLength i)
      ((0 : Polynomial ℕ).eval i) (fun _ ↦ 0) := by
    rw [Polynomial.eval_zero]
    exact flat_plan i _ _ _
  refine ⟨_,hp,slack_twice R he (hi' f hf) ?_⟩
  rw [add_sub_add_left_eq_sub,← neg_sub]
  exact neg_le.mp (abs_le.mp (ht _ f hp hf)).1

theorem circular_of_weak_density (hl : Hard dimension) (h : WeakDensity) :
    Circular := circular_of_weak_affine hl ((weak_affine_iff_density hl).mpr h)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
