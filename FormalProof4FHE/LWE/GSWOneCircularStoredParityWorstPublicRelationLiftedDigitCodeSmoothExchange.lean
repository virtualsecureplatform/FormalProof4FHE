import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeSmoothPlanted

/-! # Moving the designated bit across the disclosed coordinates -/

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

open Disclosure.Selective (avg_close)
local notation "realX" => LearningWithErrors.distr lwe
local notation "randX" => LearningWithErrors.uniformDistr lwe
local notation "chi" => RecursiveQuadraticParameters.narrow k
local notation "err" => ProbComp.sampleIID (n+1) chi
local notation "src" => batch (modulus k) (D) (n+1) W
local notation "costL" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.cost shorter k

open Disclosure.Selective (codeWires)
open Correction.Affine (Secret)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Elimination
local notation "J" => Fin (size k)
local notation "CType" => Matrix (Fin N) J R
local notation "Z" => BatchTranscript R (D) (n+2)
local notation "wires" => batch (modulus k) (D) (n+2) W
variable {m : ℕ}
local notation "Ext" => Matrix (Fin m) J R
variable (π : Fin (dimension k) ≃ Fin (n+1) ⊕ Fin m)

variable (a h : Fin m) (u : Fin m → Bool) (b : Bool)

def exchangeRows :=
  π.trans (Equiv.swap (.inl 0) (.inr h))

theorem exchange_anchor (ha : a ≠ h) :
    (exchangeRows k n π h).symm (.inr a) = π.symm (.inr a) := by
  simp [exchangeRows,Equiv.swap_apply_def,ha]

theorem exchange_secret (s : S) :
    secretRows k n (exchangeRows k n π h) (Function.update u h b) (u h) s =
      secretRows k n π u b s := by
  funext i
  simp only [secretRows,exchangeRows,Equiv.trans_apply]
  cases π i with
  | inl j =>
    cases j using Fin.cases <;> simp [Equiv.swap_apply_def]
  | inr j =>
    by_cases hj : j = h
    · simp [hj]
    simp [Equiv.swap_apply_def,hj]

variable (d : Matrix (Fin (dimension k)) (Fin (size k)) (ZMod (modulus k)) → Bool)

theorem exchange_value (ha : a ≠ h) :
    plantedValue k n π a u d b =
      plantedValue k n (exchangeRows k n π h) a (Function.update u h b) d (u h) := by
  simp only [plantedValue,exchange_anchor k n π a h ha,exchange_secret]

def uniformGap (δ : ℝ) :=
  ∀ (ρ : Fin N ≃ Fin (n+1) ⊕ Fin m) (v : Fin m → Bool),
    |plantedValue k n ρ a v d false - plantedValue k n ρ a v d true| ≤ δ

theorem change_bit {δ : ℝ} (he : uniformGap k n a d δ)
    (ρ : Fin N ≃ Fin (n+1) ⊕ Fin m) (v : Fin m → Bool) (x y : Bool) :
    |plantedValue k n ρ a v d x - plantedValue k n ρ a v d y| ≤ δ := by
  have h := he ρ v
  have hp := (abs_nonneg _).trans h
  cases x <;> cases y <;> simp [hp,h,abs_sub_comm (plantedValue k n ρ a v d true)]

theorem change_ext {δ : ℝ} (he : uniformGap k n a d δ)
    (ha : a ≠ h) (x : Bool) :
    |plantedValue k n π a u d b - plantedValue k n π a (Function.update u h x) d b| ≤ δ := by
  rw [exchange_value k n π a h u b d ha,
    exchange_value k n π a h (Function.update u h x) b d ha,
    Function.update_idem,Function.update_self]
  exact change_bit k n a d he _ _ _ _

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.Smooth
