import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutGeometricCorner

/-! # Affine response tables for geometric public perturbations -/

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

def coins (s : Secret k) (r : Tape) : Tape :=
  fun j ↦ adjust k (s j.val.1) (s j.val.2) (r j)

theorem inject (s : Secret k) : Function.Injective (coins k s) := by
  intro x y h
  funext j
  exact adjust_inj k (s j.val.1) (s j.val.2) (congrFun h j)

def noise (S : Edges) (c : Offset) (r : Tape) : Offset :=
  fun j ↦ c j + if j ∈ S then offset k (r j) else 0

def table (U : Vertices) (S : Edges) (c : Offset) (r : Tape) (t : Secret k) : Rows :=
  fun j ↦
    if j ∈ S then
      (Pi.single j.val.1 (-slope k (r j) (r j).1) + Pi.single j.val.2 (-slope k (r j) (!(r j).1)),
        c j + offset k (r j))
    else if j.val.1 ∈ U then
      (Pi.single j.val.1 (-Quarter.bit k (t j.val.2)), c j)
    else
      (Pi.single j.val.2 (-Quarter.bit k (t j.val.1)), c j)

omit [NeZero u] in
theorem evaluate (U : Vertices) (S : Edges) (hs : clique k U ⊆ S)
    (c : Offset) (r : Tape) (s : Secret k) (j : Edge k) (L : ShortRows k u) :
    planValue k (fun _ ↦ table k U S c r (maskOff k U s)) L s j =
      productBit k s j + noise k S c (coins k s r) j := by
  simp only [planValue,table,noise,productBit]
  by_cases hj : j ∈ S
  · simp only [ite_eq_left hj,dotProduct_add,dotProduct_single,coins,mul_neg]
    have hx := corner k (s j.val.1) (s j.val.2) (r j)
    simp only [Quarter.bit,binaryEmbed] at hx ⊢
    rw [add_left_comm, hx]
    abel
  simp only [ite_eq_right hj]
  by_cases ha : j.val.1 ∈ U
  · have hb : j.val.2 ∉ U := fun hb ↦ hj (hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha,hb⟩))
    simp only [ite_eq_left ha,dotProduct_single,maskOff,ite_eq_right hb,binaryEmbed,Quarter.bit]
    ring
  simp only [ite_eq_right ha,dotProduct_single,maskOff,binaryEmbed,Quarter.bit]
  ring

omit [NeZero u] in
theorem affine (U : Vertices) (S : Edges) (hs : clique k U ⊆ S)
    (c : Offset) (r : Tape) (s : Secret k) (X : PairRows) :
    upperTranslate k X (noise k S c (coins k s r)) =
      respond k (fun _ ↦ table k U S c r (maskOff k U s)) s (deletePair k s X) := by
  refine Prod.ext rfl ?_
  funext j
  refine Prod.ext rfl ?_
  simp only [upperTranslate,respond,deletePair,evaluate k U S hs]
  abel

end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
