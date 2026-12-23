import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutGeometricMass

/-! # Simultaneous unit changes inside any prescribed set of rows -/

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

private theorem optimize {α : Type} [DecidableEq α] (L : Finset α) (g : Finset α → ℝ) :
    ∃ S, S ⊆ L ∧ g ∅ - 1/4 ≤ g S ∧ ∀ j ∈ L, j ∉ S → 1 / ((L.card:ℝ)+1) ≤ 4 * (g S - g (insert j S)) := by
  let n := (L.card:ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  let a := 1/(4*(n+1))
  let obj := fun S : Finset α ↦ g S + (S.card:ℝ) * a
  obtain ⟨S,hS,h⟩ := Finset.exists_max_image L.powerset obj
    ⟨∅,Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  have hs := Finset.mem_powerset.mp hS
  refine ⟨S,hs,?_,?_⟩
  · have hm := h ∅ (Finset.mem_powerset.mpr (Finset.empty_subset _))
    simp only [obj,Finset.card_empty,Nat.cast_zero,zero_mul,add_zero] at hm
    have hb : (S.card:ℝ) * a ≤ 1/4 := by
      unfold a
      rw [mul_one_div,div_le_iff₀ (by positivity)]
      have ht : (S.card:ℝ) ≤ n := Nat.cast_le.mpr (Finset.card_le_card hs)
      linarith
    linarith
  intro j hL hj
  have hm := h (insert j S) (Finset.mem_powerset.mpr (Finset.insert_subset hL hs))
  simp only [obj,Finset.card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one] at hm
  change 1 / (n+1) ≤ _
  have he : 1 / (n+1) = 4 * a := by unfold a; field_simp
  linarith


def sensitive (f : (PairRows) → Bool) (d b : ℕ) (L S : Edges) :=
  ∀ j ∈ L, j ∉ S → jump k L.card (fun x ↦ rate k f d b S (Pi.single j x))

theorem maximize (f : (PairRows) → Bool) (d b : ℕ) (L : Edges) :
    ∃ S ⊆ L, 3/4 ≤ genuineReject k f d b + rate k f d b S 0 ∧
      (1/2 ≤ rate k f d b S 0 → sensitive k f d b L S) := by
  obtain ⟨S,hs,ha,h⟩ := optimize L (fun B ↦ rate k f d b B 0)
  refine ⟨S,hs,?_,?_⟩
  · rw [empty] at ha
    linarith
  intro ht j hj hn
  apply row_jump k L.card f d b S j hn ht
  have he : 1 / (4*((L.card:ℝ)+1)) = 1 / ((L.card:ℝ)+1) / 4 := by
    field_simp
  rw [he,div_le_iff₀ (by norm_num : (0:ℝ) < 4),mul_comm]
  exact h j hj hn

end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
