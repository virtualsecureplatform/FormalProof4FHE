import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutBlurBinaryBound

/-! # Two-sided pseudorandomness under binary shifts -/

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

theorem complement (F : Secret k → (PairRows) → Bool) (d b : ℕ) :
    rate k a (fun t X ↦ !(F t X)) d b + rate k a F d b = 1 := by
  have hh (x : Bool) : flag ((!x) = true) + flag (x = true) = 1 := by
    cases x <;> simp [flag]
  simp only [rate,trial,← Finset.expect_add_distrib,hh,Finset.expect_const Finset.univ_nonempty]

theorem density_complement (F : Secret k → (PairRows) → Bool) :
    outerDensity k a.U (fun t X ↦ !(F t X)) + outerDensity k a.U F = 1 := by
  simp only [outerDensity,← Finset.expect_add_distrib,density_not,Finset.expect_const Finset.univ_nonempty]

theorem secure (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (m : ℕ) (a : Layout i m)
        (F : Secret i → ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
        4 * Amplify.dim i ≤ a.U.card →
        (∀ t, Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {F t} (J.eval i)) →
        |rate i a F (coarseUnit i) (rootRadius i) - outerDensity i a.U F| ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := upper hl (J+1)
  refine ⟨ε,hε,h.mono ?_⟩
  intro i hi' m a F ha hf
  have hp := hi' m a F ha (fun t ↦ (hf t).budget
    (by rw [Polynomial.eval_add]; exact Nat.le_add_right _ _))
  have hn := hi' m a (fun t X ↦ !(F t X)) ha (by
    intro t
    rw [Polynomial.eval_add,Polynomial.eval_one]
    exact combine (hf t) (Builds.constant _ false) (fun x _ ↦ !x))
  rw [abs_le]
  constructor
  · linarith only [hn,complement i a F (coarseUnit i) (rootRadius i),density_complement i a F]
  linarith only [hp]

end Blur.Binary

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
