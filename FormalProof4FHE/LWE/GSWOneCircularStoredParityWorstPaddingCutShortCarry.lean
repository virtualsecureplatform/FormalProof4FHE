import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutShortDigits

/-! # An exact decomposition into binary LWE and hints with shared carries -/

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

def plainSum (a : Fin N → ZMod u) (s : Secret k) : ℤ :=
  ∑ i, if s i then ((a i).val : ℤ) else 0

def carryView (A : ShortMasks k u × ShortMasks k D) (s : Secret k)
    (e : Edge k → ℤ) : ShortRows k u × ShortRows k D :=
  (fun j ↦ (A.1 j, ((plainSum k (A.1 j) s + e j : ℤ) : ZMod u)),
   fun j ↦ (A.2 j, ((plainSum k (A.2 j) s + (if s j.val.1 ∧ s j.val.2 then 1 else 0) +
     (plainSum k (A.1 j) s + e j) / (u:ℤ) : ℤ) : Z)))

def joinView (q : ℕ) (X : ShortRows k u × ShortRows k D) : ShortRows k q :=
  fun j ↦ ((fun i ↦ joinResidues k q ((X.1 j).1 i) ((X.2 j).1 i)),
    joinResidues k q (X.1 j).2 (X.2 j).2)

theorem plain_sum_dot (a : Fin N → ZMod u) (s : Secret k) :
    (plainSum k a s : ZMod u) = dotProduct (binaryEmbed s) a := by
  simp only [plainSum,Int.cast_sum,dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  cases h : s i <;> simp [binaryEmbed,h]

theorem low_is_lwe (A : ShortMasks k u × ShortMasks k D) (s : Secret k)
    (e : Edge k → ℤ) (j : Edge k) :
    (carryView k A s e).1 j = (A.1 j,dotProduct (binaryEmbed s) (A.1 j) + (e j : ZMod u)) := by
  simp only [carryView,Int.cast_add,plain_sum_dot]

omit [NeZero q] [NeZero u] in
theorem joined_dot (A : ShortMasks k u × ShortMasks k D) (s : Secret k) (j : Edge k) :
    dotProduct (binaryEmbed s) (joinMasks k q A j) =
      (plainSum k (A.1 j) s : ZMod q) + (u:ZMod q)*(plainSum k (A.2 j) s : ZMod q) := by
  simp only [plainSum,Int.cast_sum,dotProduct,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases h : s i <;> simp [binaryEmbed,h,joinMasks,joinResidues]

omit [NeZero q] in
theorem carry_exact (hq : q = u*D) (A : ShortMasks k u × ShortMasks k D)
    (s : Secret k) (e : Edge k → ℤ) :
    joinView k q (carryView k A s e) = shortRows k (joinMasks k q A) s e u := by
  funext j
  apply Prod.ext
  · rfl
  simp only [joinView,carryView,shortRows,join_carry k hq,joined_dot]
  split <;> simp <;> ring

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
