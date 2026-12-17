import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutAmplifyBound

/-! # Only linearly many internal pairs remain at the amplified dimension -/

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



namespace Amplify
open Mini.Remix
variable {ℓ : ℕ}
local notation "ww" => ((width k - cutoff k)+(width k - cutoff k))
local notation "R" => ZMod (modulus ℓ)
local notation "M" => (count ℓ + count ℓ)
local notation "Big" => BatchTranscript R N M
local notation "Pads" => Masks (modulus ℓ) N M
local notation "Err" => Fin M → R
local notation "Full" => BatchTranscript R N E₀
local notation "Tape" => Recycle.Coins M E₀
local notation "slot" => Fintype.equivFin (Edge k)
local notation "Vec" => Recycle.Vec (modulus ℓ) N
local notation "Col" => Recycle.Col (modulus ℓ) N
local notation "wide" => width ℓ
local notation "raw" => batch (modulus ℓ) N M (width ℓ)
local notation "Thin" => ProbComp.sampleIID M (narrow ℓ)
local notation "noise" => fun (b : ℕ) (x : Edge k → Fin (2*b+1)) (j : Edge k) ↦ (integerBox k b x j : T)

theorem linear (h : 9 ≤ k) : dim k ^ 2 ≤ (2*9^5) * N := by
  have hs : 3 ≤ Nat.sqrt k := Nat.le_sqrt.mpr h
  have hh : (atRoot k + 1)^2 ≤ 9 * (k+1) := by
    calc
      _ ≤ (3*Nat.sqrt k)^2 := Nat.pow_le_pow_left (by unfold atRoot; omega) _
      _ ≤ _ := by
        rw [mul_pow,sq (Nat.sqrt k)]
        exact Nat.mul_le_mul_left 9 ((Nat.le_sqrt.mp (le_refl (Nat.sqrt k))).trans (Nat.le_succ k))
  rw [dim,dim_formula,dim_formula]
  calc
    _ = 4 * ((atRoot k+1)^2)^5 := by ring
    _ ≤ 4 * (9*(k+1))^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh _)
    _ = _ := by ring

theorem sparse (c : ℕ) : ∀ᶠ i in atTop, c * dim i ≤ dimension i := by
  filter_upwards [eventually_ge_atTop 9,eventually_ge_atTop (c^2*(2*9^5))] with i hi hb
  have hd : c^2*(2*9^5) ≤ dimension i := by
    rw [dim_formula]
    exact hb.trans ((Nat.le_succ i).trans ((Nat.le_self_pow (by decide : 5 ≠ 0) _).trans
      (by change (i+1)^5 ≤ 2*(i+1)^5; omega)))
  have he : (c * dim i)^2 ≤ dimension i ^ 2 := by
    rw [mul_pow]
    refine (Nat.mul_le_mul_left _ (linear i hi)).trans ?_
    rw [← mul_assoc,sq (dimension i)]
    exact Nat.mul_le_mul_right _ hd
  nlinarith

end Amplify

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
