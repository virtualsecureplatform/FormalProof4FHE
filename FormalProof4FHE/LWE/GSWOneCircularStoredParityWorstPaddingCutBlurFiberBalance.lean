import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutBlurFiberBound

/-! # Exact conservation of weight and opposite signed mask shifts -/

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




namespace Blur.Binary.Paired

local notation "ww" => ((width k - cutoff k) + (width k - cutoff k))
local notation "Row" => Fin N → T
local notation "Rows" => ShortRows k D
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

namespace Fiber

variable (p : Pairing k) (v : Secret k)

def weight (s : Secret k) := ∑ i, if s i then 1 else (0 : ℕ)

theorem balance (hv : mixed k p v) (s t : Secret k) :
    weight k (orient k p v s) = weight k (orient k p v t) := by
  unfold weight
  conv_lhs => rw [fold_pair k p]
  conv_rhs => rw [fold_pair k p]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro i hi'
    rw [on_left k p v s i hi',on_right k p v hv s i hi',on_left k p v t i hi',
      on_right k p v hv t i hi']
    cases s i <;> cases t i <;> rfl
  apply Finset.sum_congr rfl
  intro i hi'
  simp only [Finset.mem_compl,Finset.mem_union,not_or] at hi'
  simp [orient,plug,shear,hi'.1,hi'.2]

def delta (c s : Secret k) (i : Fin N) : Z :=
  (if s i then 1 else 0) - (if c i then 1 else 0)

theorem opposite (hv : mixed k p v) (s t : Secret k) (i : Fin N) (hi' : i ∈ p.left) :
    delta k (orient k p v t) (orient k p v s) (p.next i) =
      -delta k (orient k p v t) (orient k p v s) i := by
  unfold delta
  rw [on_left k p v s i hi',on_right k p v hv s i hi',on_left k p v t i hi',
    on_right k p v hv t i hi']
  cases s i <;> cases t i <;> simp

omit [NeZero u] in
theorem action (c s : Secret k) (X : PairRows) (j : Edge k) :
    (shifted k p c s X).2 j = ((X.2 j).1 +
      (if insidePair k (zone k p) j then Pi.single j.val.1 (delta k c s j.val.2) else 0),
        (X.2 j).2) := by
  change ((X.2 j).1 + displacement k (layout k p) _ j, _) = _
  by_cases h : insidePair k (layout k p).U j
  · have ht : insidePair k (zone k p) j := h
    simp only [displacement,dite_eq_left h,ite_eq_left ht,Pi.add_apply,Pi.neg_apply,offset_on,
      delta,sub_eq_add_neg]
  have ht : ¬ insidePair k (zone k p) j := h
  simp only [displacement,dite_eq_right h,ite_eq_right ht]

end Fiber
end Blur.Binary.Paired

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
