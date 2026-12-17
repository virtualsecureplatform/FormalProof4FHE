import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeSmoothSyndrome

/-! # Hiding a designated bit in a sum of padded real samples -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.Smooth
open GSWSelfKey Prediction BoundedMoment GSWSampling Security
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open TFHE.NoiseBounds LatticeCrypto

open Triangle.FreeMask.Extract (size)
open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)
variable (k : ℕ)
local notation "N" => dimension k
local notation "R" => ZMod (modulus k)
local notation "D" => size k - 1
local notation "Y" => Fin (D) → R
local notation "K" => (Fintype.card (Y) : ℝ)
local notation "M" => (2^k : ℕ)
local notation "B" => dimension k * narrowPrecision k

open LeftoverHash
open Correction.Affine.Rigidity.Public (swap)
variable (n : ℕ)
local notation "S" => Prediction.Bits n
local notation "W" => width k
local notation "AType" => Matrix (Fin (D)) (Fin (n+1)) R
local notation "V" => Fin (n+1) → R
local notation "X" => (AType) × (V)
local notation "Coins" => Fin n → Fin (M) × Fin (M)
local notation "Raw" => Fin n → Y
local notation "Out" => (Y) × R
local notation "lwe" => binary (D) (n+1) (RecursiveQuadraticParameters.narrow k)

def answer (f : Observer k n) (b : Bool) (a : Coins) (s : S) (x : X) : Bool :=
  f (padded k n a x) (syndrome k n (padded k n a x) b s)

noncomputable def pay (f : Observer k n) (b : Bool) (x : X) :=
  expectation ($ᵗ (Coins)) fun a ↦ expectation ($ᵗ S) fun s ↦
    if answer k n f b a s x then (1:ℝ) else 0

def splitMask : ((Y) × (Raw)) ≃ (AType) where
  toFun x := rows k n x.1 x.2
  invFun A := (fun i ↦ A i 0,fun j i ↦ A i j.succ)
  left_inv x := by simp [rows]
  right_inv A := by
    ext i j
    cases j using Fin.cases <;> simp [rows]

theorem mask_mean (f : (AType) → ℝ) :
    expectation ($ᵗ (AType)) f = expectation ($ᵗ (Y)) fun y ↦
      expectation ($ᵗ (Raw)) fun A ↦ f (rows k n y A) := by
  rw [← mean_product (fun p : (Y) × (Raw) ↦ f (rows k n p.1 p.2)),
    SquaredBias.expectation_uniform_eq_sum_div,SquaredBias.expectation_uniform_eq_sum_div,
    Fintype.card_congr (splitMask k n)]
  exact congrArg (· / _) (Equiv.sum_comp (splitMask k n) f).symm

theorem fixed_real (hn : reserve k ≤ n) (hu : n ≤ N) (f : Observer k n)
    (y z : Y) (e : V) (he : ∀ i, (centeredRepr (e i)).natAbs ≤ narrowPrecision k) :
    |(expectation ($ᵗ (Raw)) fun A ↦ pay k n f false (rows k n y A,z ᵥ* rows k n y A + e)) -
      (expectation ($ᵗ (Raw)) fun A ↦ pay k n f true (rows k n y A,z ᵥ* rows k n y A + e))|
      ≤ slack k := by
  let F := fun (w : (Raw) × (Coins)) (v : Out) ↦
    if f (padded k n w.2 (rows k n y w.1,z ᵥ* rows k n y w.1 + e)) (shear k z v)
    then (1:ℝ) else 0
  have hp : 1 ≤ N := by
    have hh : N = 2 * scale k ^ 5 := by
      simp [dimension,RecursiveFeatureBootstrapParameters.dimension,
        RecursiveFeaturePublicKeyParameters.dimension,binaryDimension]
    rw [hh]
    exact Nat.one_le_iff_ne_zero.mpr (by unfold scale; positivity)
  have hz := (he 0).trans (Nat.le_mul_of_pos_left _ hp)
  have hb := reserve_gap k hn hu (errSum k n e) y (centeredRepr (e 0)) F
    (fun _ _ ↦ by unfold F; split <;> norm_num) (err_short k n hu e he) hz
  rw [gap,← centeredRepr_intCast,← Finset.univ_product_univ,Finset.expect_product] at hb
  simp only [pay,answer,syndrome_real,Bool.false_eq_true,ite_false,ite_true,add_zero,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
    ← Finset.expect_sub_distrib]
  exact hb

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.Smooth
