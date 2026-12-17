import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutStridePrefix

/-! # Boolean circuit bounds for the two prediction trials -/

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


theorem stride_trial_gates (hk : 1 ≤ k) (j : Edge k) (f : (Tr) → Bool)
    (J : Polynomial ℕ) (hf : Builds Src {f} (J.eval k))
    (a : Z) (v : Secret k) (t : Z) (c h : Bool) :
    Builds Src {fun X ↦ strideTrial k j f a X v t c h} ((strideBudget J).eval k) := by
  let z := if c then 2*a*t+a else 2*a*t
  let g := strideTest k j (bitWeights k v) f a z
  have hg : Builds Src {g} ((planBudget 0+J).eval k) :=
    stride_test_gates k hk j _ J _ hf a z
  let H := fun X ↦ g (if h then slide k (Pi.single j 1) X else X)
  have ht : Builds Src {H} ((planBudget 0+(planBudget 0+J)).eval k) := by
    cases h
    · exact hg.budget (by simp only [Polynomial.eval_add]; exact Nat.le_add_left _ _)
    exact slide_gates k hk _ _ hg _
  unfold strideBudget
  rw [Polynomial.eval_add,Polynomial.eval_one]
  exact combine ht (Builds.constant _ false) (fun y _ ↦ if c = h then y else !y)

noncomputable def agreementBudget (J : Polynomial ℕ) := strideBudget J + strideBudget J + 1

theorem agree_gates (hk : 1 ≤ k) (j : Edge k) (f : (Tr) → Bool)
    (J : Polynomial ℕ) (hf : Builds Src {f} (J.eval k)) (a : Z)
    (v w : Secret k) (t z : Z) (c h l p : Bool) :
    Builds Src {fun X ↦ decide (strideTrial k j f a X v t c h =
      strideTrial k j f a X w z l p)} ((agreementBudget J).eval k) := by
  unfold agreementBudget
  rw [Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_add]
  exact combine (stride_trial_gates k hk j f J hf a v t c h)
    (stride_trial_gates k hk j f J hf a w z l p) (fun x y ↦ decide (x = y))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
