import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutGeometricCap

/-! # Public paths on selected high bodies and their mean length -/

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
local notation "Random" => Coin w₀
local notation "Tape" => Edge k → Random
local notation "Offset" => Edge k → Z

def path (S : Edges) (r : Tape) (j : Edge k) :=
  if j ∈ S then steps (depth S.card) w₀ (r j).2 else 0

def total (z : Edge k → ℕ) := ∑ j, z j

def embed (z : Edge k → ℕ) : Offset := fun j ↦ (z j : Z)

theorem exact_path (S : Edges) (r : Tape)
    (h : total k (path k S r) < budget S.card) :
    embed k (path k S r) = noise k S 0 r := by
  funext j
  by_cases hj : j ∈ S
  · have ht : path k S r j ≤ total k (path k S r) :=
      Finset.single_le_sum (f := path k S r) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
    simp only [path,ite_eq_left hj] at ht
    have he := fits S.card
    simpa only [embed,path,noise,Pi.zero_apply,zero_add,ite_eq_left hj] using
      short k (depth S.card) (r j) (by omega)
  simp [embed,path,noise,hj]

theorem average (S : Edges) :
    (𝔼 r : Tape, (total k (path k S r) : ℝ)) ≤ (budget S.card:ℝ)/4 := by
  let l := depth S.card
  have hm (j : Edge k) : (𝔼 r : Tape, (path k S r j : ℝ)) ≤
      if j ∈ S then (l:ℝ)/2 else 0 := by
    by_cases hj : j ∈ S
    · simp only [path,ite_eq_left hj]
      rw [← slope_resample (fun r : Tape ↦ (steps l w₀ (r j).2 : ℝ)) j]
      simp only [Function.update_self,Finset.expect_const Finset.univ_nonempty]
      exact cost l w₀
    simp [path,hj]
  simp only [total,Nat.cast_sum,Finset.expect_sum_comm]
  refine (Finset.sum_le_sum (fun j _ ↦ hm j)).trans ?_
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,
    nsmul_eq_mul]
  simp only [budget,l,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  linarith

end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
