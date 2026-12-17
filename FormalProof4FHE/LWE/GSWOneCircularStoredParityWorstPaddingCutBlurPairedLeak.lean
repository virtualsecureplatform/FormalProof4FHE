import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutBlurPairedBound

/-! # Two-sided security with compatible observations -/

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




namespace Blur.Binary.Paired

local notation "ww" => ((width k - cutoff k) + (width k - cutoff k))
local notation "Row" => Fin N → T
local notation "Rows" => ShortRows k D
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

variable (a : Layout k m)
local notation "Tests" => Secret k → Secret k → (PairRows) → Bool

theorem complement (F : Tests) (d b : ℕ) :
    prob k a (fun s z X ↦ !(F s z X)) d b + prob k a F d b = 1 := by
  have hh (x : Bool) : flag ((!x) = true) + flag (x = true) = 1 := by
    cases x <;> simp [flag]
  simp only [prob,run,trial,← Finset.expect_add_distrib,hh,Finset.expect_const Finset.univ_nonempty]

theorem density_complement (F : Tests) :
    ideal k (fun s z X ↦ !(F s z X)) + ideal k F = 1 := by
  simp only [ideal,← Finset.expect_add_distrib,density_not,Finset.expect_const Finset.univ_nonempty]

theorem secure (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (m n : ℕ) (a : Layout i m) (C : Finset (Fin (dimension i)))
        (c : Fin (dimension i) → Fin n)
        (F : Secret i → Secret i → ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
        C ⊆ a.U → 12 * Amplify.dim i ≤ C.card → n ≤ Amplify.dim i → Compatible i C c F →
        (∀ s z, Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {F s z} (J.eval i)) →
        |prob i a F (coarseUnit i) (rootRadius i) - ideal i F| ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := upper hl (J+1)
  refine ⟨ε,hε,h.mono ?_⟩
  intro i hi' m n a C c F hC ha hn hc hf
  have hp := hi' m n a C c F hC ha hn hc (fun s z ↦ (hf s z).budget
    (by rw [Polynomial.eval_add]; exact Nat.le_add_right _ _))
  have hn := hi' m n a C c (fun s z X ↦ !(F s z X)) hC ha hn (by
    intro p t hz he s
    funext X
    dsimp only
    rw [hc p t hz he s]) (by
    intro s z
    rw [Polynomial.eval_add,Polynomial.eval_one]
    exact combine (hf s z) (Builds.constant _ false) (fun x _ ↦ !x))
  rw [abs_le]
  constructor
  · linarith only [hn,complement i a F (coarseUnit i) (rootRadius i),density_complement i F]
  linarith only [hp]


end Blur.Binary.Paired

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
