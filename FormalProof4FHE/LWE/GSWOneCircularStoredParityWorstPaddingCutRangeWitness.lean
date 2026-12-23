import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutRangeMove

/-! # Verifying a proposed preimage of the exterior answer -/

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


local notation "High" => ShortMasks k D
local notation "Rows" => ShortRows k D
local notation "Vec" => Fin m → Z

local notation "Delta" => Edge k → Z
local notation "Input" => Secret k → (Tr) → ℝ
local notation "Bin" => ZMod 2
local notation "Word" => Fin N → Bin
local notation "Mat" => Matrix (Fin N) (Fin m) (ZMod 2)
namespace Blur



noncomputable def checkCost (J K : Polynomial ℕ) :=
  size * (planBudget (2*(Polynomial.X+1)*(K+1)) + J + 0 + 1 + 1)

noncomputable def verifyShift (g : (Tr) → Secret k) (U : Finset (Fin N))
    (p : Secret k → (Tr) → Prediction.Bits U.card) (t : Secret k) (X : Tr) :=
  decide (cubeOutput k g (canonical k U) X (p t X) = t)

theorem verifyShift_build (hk : 1 ≤ k) (J K : Polynomial ℕ) (g : (Tr) → Secret k)
    (hg : ∀ o, Builds (Src) {fun Y ↦ g Y o} (J.eval k))
    (U : Finset (Fin N)) (p : Secret k → (Tr) → Prediction.Bits U.card)
    (hp : ∀ t j, Builds (Src) {fun X ↦ p t X j} (K.eval k)) (t : Secret k) :
    Builds (Src) {verifyShift k g U p t} ((checkCost J K).eval k) := by
  let a := canonical k U
  let b := (planBudget (2*(Polynomial.X+1)*(K+1))).eval k + J.eval k
  have hc (j : Fin N) : Builds (Src) {fun X ↦ cubeOutput k g a X (p t X) j} b := by
    simp only [cubeOutput,maskOff]
    by_cases h : j ∈ a.U
    · simp only [ite_eq_left h]
      exact (Builds.constant _ false).budget (Nat.zero_le _)
    simp only [ite_eq_right h]
    simpa only [pull,Set.image_singleton,Function.comp_def,proposed] using!
      (proposed_gates k hk a (p t) K (hp t)).series ((hg j).subst (proposed k a (p t)))
  have hb := IntervalCover.Circuit.Gates.Validation.every (fun j X ↦
    cubeOutput k g a X (p t X) j = t j)
    (fun j ↦ combine (hc j) (Builds.constant _ (t j)) (fun x y ↦ decide (x = y)))
  have he : verifyShift k g U p t = fun X ↦
      @decide (∀ j, cubeOutput k g a X (p t X) j = t j) Fintype.decidableForallFintype := by
    funext X
    exact decide_eq_decide.mpr funext_iff
  rw [he]
  simpa only [Fintype.card_fin,b,checkCost,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_one,Polynomial.eval_zero,size_eq] using hb

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
