import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointOrbitRobust

open Filter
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

namespace Orbit

namespace Canon

variable (K : AddSubgroup (Edge k → ZMod (radixSize k)))

def digit (i : ℕ) (x : Z) := x.val.testBit i

theorem radix (hk : 1 ≤ k) : radixSize k = 2^(upperLength k) := by
  unfold Disclosure.Selective.Counts.radixSize
  rw [Disclosure.Selective.Counts.high_width k hk]
  rfl

theorem digit_add (hk : 1 ≤ k) (i : ℕ) (hi' : i < upperLength k)
    (x y : Z) (hy : ∀ j < i, digit k j y = false) :
    digit k i (x+y) = (digit k i y ^^ digit k i x) := by
  have hz : y.val % 2^i = 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases h : j < i
    · simpa [digit,Nat.testBit_mod_two_pow,h] using hy j h
    simp [Nat.testBit_mod_two_pow,h]
  obtain ⟨t,ht⟩ := Nat.dvd_of_mod_eq_zero hz
  unfold digit
  have hm : (x.val + y.val) % D = (x.val + y.val) % 2^(upperLength k) := congrArg (Nat.mod (x.val+y.val)) (radix k hk)
  rw [ZMod.val_add,hm,Nat.testBit_mod_two_pow,decide_eq_true hi',Bool.true_and,
    ht,add_comm,Nat.testBit_mul_two_pow_add_eq]
  have he := Nat.testBit_mul_two_pow_add_eq t 0 i
  simpa using congrArg (fun b ↦ b ^^ x.val.testBit i) he.symm

structure Pivot where
  j : Edge k
  i : ℕ
  lt : i < upperLength k
  v : Offset
  mem : v ∈ K
  one : digit k i (v j) = true
  low : ∀ h ∈ K, ∀ t < i, digit k t (h j) = false

theorem pivot (hk : 1 ≤ k) (hn : ∃ v ∈ K, v ≠ 0) : Nonempty (Pivot k K) := by
  obtain ⟨v,hv,hz⟩ := hn
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hz
  have hh : ∃ i, ∃ a ∈ K, digit k i (a j) = true := by
    by_contra! h
    apply hj
    apply ZMod.val_injective
    apply Nat.eq_of_testBit_eq
    intro i
    simpa [digit] using h i v hv
  obtain ⟨a,ha,he⟩ := Nat.find_spec hh
  refine ⟨⟨j,Nat.find hh,?_,a,ha,he,?_⟩⟩
  · by_contra! h
    have hl := (a j).val_lt.trans_eq (radix k hk)
    exact Bool.false_ne_true ((Nat.testBit_lt_two_pow
      (hl.trans_le (Nat.pow_le_pow_right (by decide) h))).symm.trans he)
  intro b hb t ht
  cases hx : digit k t (b j)
  · rfl
  exact False.elim (Nat.find_min hh ht ⟨b,hb,hx⟩)

end Canon

end Orbit
end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
