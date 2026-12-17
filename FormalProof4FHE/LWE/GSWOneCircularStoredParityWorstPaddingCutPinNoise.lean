import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutUnitRecovery

/-! # Random affine corrections supported on guessed subcubes -/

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

local notation "Pad" => Edge k → Fin N → Z
local notation "Pins" => Fin N → Bool

def readPins (p : Fin m → Fin N) (s : Secret k) : Fin m → Bool := s ∘ p

def pinRandMask (p : Fin m → Fin N) (R : Edge k → Fin m → Z) : Pad :=
  fun j ↦ ∑ a, Pi.single (p a) (R j a)

def pinRandom (p : Fin m → Fin N) (v : Fin m → Bool) (R : Edge k → Fin m → Z) :
    ShortRows k D :=
  fun j ↦ (pinRandMask k p R j, dotProduct (binaryEmbed v) (R j))

def pinNoise (p : Fin m → Fin N) (v : Fin m → Bool) (s : Secret k)
    (R : Edge k → Fin m → Z) : Edge k → Z :=
  fun j ↦ dotProduct (binaryEmbed v) (R j) -
    dotProduct (binaryEmbed (readPins k p s)) (R j)

theorem pin_dot (p : Fin m → Fin N) (R : Edge k → Fin m → Z)
    (s : Secret k) (j : Edge k) :
    dotProduct (binaryEmbed s) (pinRandMask k p R j) =
      dotProduct (binaryEmbed (readPins k p s)) (R j) := by
  simp only [pinRandMask,dotProduct_sum,dotProduct_single]
  rfl

theorem pin_noise_zero (p : Fin m → Fin N) (s : Secret k) (R : Edge k → Fin m → Z) :
    pinNoise k p (readPins k p s) s R = 0 := by
  funext j
  simp [pinNoise]

theorem pin_noise_shift (p : Fin m → Fin N) (v : Fin m → Bool) (s : Secret k)
    (hv : v ≠ readPins k p s) (y : Edge k → Z) :
    ∃ H : Edge k → Fin m → Z, ∀ R,
      pinNoise k p v s (R+H) = pinNoise k p v s R + y := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hv
  refine ⟨fun j ↦ Pi.single a (if v a then y j else -y j),?_⟩
  intro R
  funext j
  simp only [pinNoise,Pi.add_apply,dotProduct_add,dotProduct_single]
  cases hv' : v a <;> cases hs : readPins k p s a <;>
    simp [binaryEmbed,hv',hs] at ha ⊢ <;> abel

theorem pin_noise_blind (p : Fin m → Fin N) (v : Fin m → Bool) (s : Secret k)
    (hv : v ≠ readPins k p s) (y : Edge k → Z) (F : (Edge k → Z) → ℝ) :
    (𝔼 R, F (pinNoise k p v s R + y)) = 𝔼 R, F (pinNoise k p v s R) := by
  obtain ⟨H,hh⟩ := pin_noise_shift k p v s hv y
  apply Fintype.expect_equiv (Equiv.addRight H)
  intro R
  change _ = F (pinNoise k p v s (R+H))
  rw [hh]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
