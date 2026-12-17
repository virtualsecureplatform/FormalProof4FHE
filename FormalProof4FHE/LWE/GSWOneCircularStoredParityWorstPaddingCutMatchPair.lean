import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutMenuSecurity

/-! # Independent coordinates in a uniform batch -/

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

namespace Blur


private def refresh {α : Type} (i : Fin n) :
    ((Fin n → α) × α) ≃ ((Fin n → α) × α) :=
  let g : ((Fin n → α) × α) → ((Fin n → α) × α) :=
    fun x ↦ (Function.update x.1 i x.2,x.1 i)
  have h : Function.Involutive g := by
    intro x
    simp [g]
  ⟨g,g,h,h⟩

theorem fresh_index {α : Type} [Fintype α] [Nonempty α] (i : Fin n) (f : (Fin n → α) → ℝ) :
    (𝔼 x, f x) = 𝔼 x, 𝔼 y, f (Function.update x i y) := by
  have h := Fintype.expect_equiv (refresh (α := α) i)
    (fun x ↦ f x.1) (fun x ↦ f (Function.update x.1 i x.2)) (by intro x; simp [refresh])
  simpa only [← Finset.univ_product_univ,Finset.expect_product,
    Finset.expect_const Finset.univ_nonempty] using h

theorem index_mean {α : Type} [Fintype α] [Nonempty α] (i : Fin n) (f : α → ℝ) :
    (𝔼 x : Fin n → α, f (x i)) = 𝔼 y, f y := by
  rw [fresh_index i]
  simp only [Function.update_self,Finset.expect_const Finset.univ_nonempty]

theorem pair_mean {α : Type} [Fintype α] [Nonempty α] (i j : Fin n) (h : i ≠ j)
    (f : α → α → ℝ) :
    (𝔼 x : Fin n → α, f (x i) (x j)) = 𝔼 y, 𝔼 z, f y z := by
  rw [fresh_index j]
  simp only [Function.update_self,Function.update_of_ne h]
  exact index_mean i (fun y ↦ 𝔼 z, f y z)

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
