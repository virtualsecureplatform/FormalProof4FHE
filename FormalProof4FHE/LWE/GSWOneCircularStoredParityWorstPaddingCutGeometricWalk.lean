import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutGeometricUpdate

/-! # A deterministic unit step at a high acceptance level -/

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

def limit (m : ℕ) := budget (8*(m+1))

theorem limit_pos (m : ℕ) : 0 < limit m := by unfold limit budget; positivity

def jump (m : ℕ) (F : Z → ℝ) :=
  ∃ t : ℕ, t < limit m ∧ 1/4 ≤ F t ∧
    1 / (limit m : ℝ) < F t - F ((t:Z)+1)

theorem increment (m : ℕ) (F : Z → ℝ) (hn : ¬jump k m F)
    (hf : 1/2 ≤ F 0) (n : ℕ) (ht : 4*(n:ℝ) < (limit m:ℝ)) :
    F 0 ≤ F n + n / (limit m:ℝ) := by
  have hb : 0 < (limit m:ℝ) := by exact_mod_cast limit_pos m
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ] at ht
    have hx := ih (by linarith)
    have hy : (n:ℝ) / limit m < 1/4 := (div_lt_iff₀ hb).mpr (by linarith)
    have hm : n < limit m := by exact_mod_cast (by linarith : (n:ℝ) < limit m)
    have hs : F n - F ((n:Z)+1) ≤ 1/(limit m:ℝ) :=
      not_lt.mp (fun h ↦ hn ⟨n,hm,by linarith,h⟩)
    rw [Nat.cast_succ,Nat.cast_succ,add_div]
    linarith

theorem pointwise (m : ℕ) (F : Z → ℝ) (hn : ¬jump k m F)
    (hf : 1/2 ≤ F 0) (hb : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (z : Random) :
    F 0 ≤ F (offset k z) +
      4*(steps (depth (8*(m+1))) w₀ z.2 : ℝ) / (limit m:ℝ) := by
  let n := steps (depth (8*(m+1))) w₀ z.2
  have hp : 0 < (limit m:ℝ) := by exact_mod_cast limit_pos m
  by_cases ht : 4*(n:ℝ) < (limit m:ℝ)
  · have hd : 4*n < limit m := by exact_mod_cast ht
    have hx : n < 2 ^ depth (8*(m+1)) - 1 :=
      lt_of_lt_of_le (by omega : n < limit m) (Nat.le_sub_one_of_lt (fits _))
    rw [← short k _ _ hx]
    exact (increment k m F hn hf n ht).trans
      (add_le_add le_rfl (div_le_div_of_nonneg_right (by unfold n; linarith) hp.le))
  have he := (le_div_iff₀ hp).mpr (show 1 * (limit m:ℝ) ≤ 4*(n:ℝ) by linarith)
  exact (hb _).2.trans (he.trans (le_add_of_nonneg_left (hb _).1))

end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
