import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointCosets

/-! # A detectable gap at one binary digit -/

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




namespace Geometric

open Quarter (clique)
local notation "Rows" => ShortRows k D
local notation "w₀" => (width k - cutoff k)
local notation "Vertices" => Finset (Fin N)
local notation "Edges" => Finset (Edge k)

namespace Rectangle

open Blur.Binary.Paired
local notation "Index" => Fin N × Fin N
local notation "Random" => Coin w₀
local notation "Tape" => (Index) → Random
local notation "Offset" => Edge k → Z
local notation "Mask" => Fin N → Z

local notation "Cells" => Finset (Index)
local notation "MatrixZ" => (Index) → Z

namespace Joint

private theorem step_bound {a b c d p q r t : ℝ} (ha : a+b = 2*p)
    (hc : c+d = 2*q) (hp : p-q ≤ r*t) (hb : a-b ≤ t) (hd : d-c ≤ t) :
    a-c ≤ (r+1)*t := by linarith

theorem compare_cosets (F : Z → ℝ) (δ r : ℝ) (a x y : Z)
    (h : ∀ z, coset k F (a*2) z - coset k F (a*2) (z+a) ≤ δ)
    (hp : coset k F a x - coset k F a y ≤ r*δ) :
    coset k F (a*2) x - coset k F (a*2) y ≤ (r+1)*δ := by
  have hz : coset k F (a*2) (y+a+a) = coset k F (a*2) y := by
    rw [show y+a+a = y+a*2 by ring]
    exact periodic k F (a*2) y
  have hy : coset k F (a*2) (y+a) - coset k F (a*2) y ≤ δ :=
    le_trans (le_of_eq (congrArg (fun z ↦ coset k F (a*2) (y+a) - z) hz.symm)) (h (y+a))
  exact step_bound (halve k F a x) (halve k F a y) hp (h x) hy

theorem telescope (F : Z → ℝ) (δ : ℝ) (n : ℕ)
    (h : ∀ i < n, ∀ x, coset k F ((2:Z)^i*2) x -
      coset k F ((2:Z)^i*2) (x+2^i) ≤ δ) (x y : Z) :
    coset k F (2^n) x - coset k F (2^n) y ≤ n*δ := by
  induction n with
  | zero =>
    have he (z : Z) : coset k F 1 z = 𝔼 a, F a := by
      apply Fintype.expect_equiv (Equiv.addLeft z)
      intro a
      simp
    simp only [pow_zero,he,sub_self,Nat.cast_zero,zero_mul,le_refl]
  | succ n ih =>
    have hu := ih (fun i hi' ↦ h i (Nat.lt_succ_of_lt hi'))
    rw [pow_succ,Nat.cast_succ]
    exact compare_cosets k F δ n (2^n) x y (h n (Nat.lt_succ_self _)) hu

theorem scale_gap (hk : 1 ≤ k) (F : Z → ℝ) (δ : ℝ)
    (h : (upperLength k:ℝ)*δ < F 0 - F 1) :
    ∃ i < upperLength k, ∃ x, δ < coset k F ((2:Z)^i*2) x -
      coset k F ((2:Z)^i*2) (x+2^i) := by
  by_contra! hn
  have ht := telescope k F δ (upperLength k) hn 0 1
  have hr : radixSize k = 2^(upperLength k) := by
    unfold Disclosure.Selective.Counts.radixSize
    rw [Disclosure.Selective.Counts.high_width k hk]
    rfl
  have hz : (2:Z)^(upperLength k) = 0 := by
    have he := congrArg (Nat.cast : ℕ → Z) hr.symm
    rw [Nat.cast_pow,Nat.cast_ofNat,ZMod.natCast_self] at he
    exact he
  simp only [hz,coset,zero_mul,add_zero,Finset.expect_const Finset.univ_nonempty] at ht
  exact not_lt.mpr ht h

end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
