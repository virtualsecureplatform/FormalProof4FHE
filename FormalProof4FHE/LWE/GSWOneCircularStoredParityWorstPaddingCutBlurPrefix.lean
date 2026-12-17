import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutBlurBoundary

/-! # A union bound for all the high mask tags -/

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


noncomputable def edgesCost (tag : Z → ℕ) (B : High) :=
  ∑ l, flag (changes k tag (B l l.val.1))

theorem jump_at (tag : Z → ℕ) (l : Edge k) :
    (𝔼 B : High, flag (changes k tag (B l l.val.1))) = jump k tag := by
  let F := fun B : High ↦ flag (changes k tag (B l l.val.1))
  have he (x : Z) : (𝔼 B, F (B + maskUnit k l l.val.1 x)) = 𝔼 B, F B :=
    Rotation.shifted_mean F _
  have ht (B : High) : (𝔼 x, F (B + maskUnit k l l.val.1 x)) = jump k tag := by
    simp only [F,maskUnit,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Pi.add_apply,Pi.single_eq_same]
    exact Fintype.expect_equiv (Equiv.addLeft (B l l.val.1)) _ _ (fun _ ↦ rfl)
  calc
    _ = 𝔼 x, 𝔼 B, F (B + maskUnit k l l.val.1 x) := by
      simp_rw [he]
      rw [Finset.expect_const Finset.univ_nonempty]
    _ = _ := by
      rw [Finset.expect_comm]
      simp_rw [ht]
      rw [Finset.expect_const Finset.univ_nonempty]

theorem cost_mean (tag : Z → ℕ) :
    (𝔼 A : PairMasks, edgesCost k tag A.2) = (E₀:ℝ)*jump k tag := by
  rw [← Finset.univ_product_univ,Finset.expect_product]
  simp only [edgesCost,Finset.expect_sum_comm,jump_at,Finset.expect_const Finset.univ_nonempty,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

def Tagged (U : Finset (Fin N)) (tag : Z → ℕ) (f : (PairRows) → Bool) :=
  ∀ X Y, visible k U X Y →
    (∀ l, tag ((X.2 l).1 l.val.1) = tag ((Y.2 l).1 l.val.1)) → f X = f Y

omit [NeZero u] in
theorem safe_tag (a : Layout k m) (tag : Z → ℕ) (X : PairRows) (s : Secret k)
    (h : ∀ l, ¬changes k tag ((X.2 l).1 l.val.1)) (l : Edge k) :
    tag (((move k a (secretOffset k a s) X).2 l).1 l.val.1) =
      tag ((X.2 l).1 l.val.1) := by
  by_cases hl : insidePair k a.U l
  · have ht : tag ((X.2 l).1 l.val.1 + 1) = tag ((X.2 l).1 l.val.1) := not_not.mp (h l)
    simp only [move,displacement,dite_eq_left hl,Pi.add_apply,Pi.single_eq_same,offset_on]
    split
    · exact ht
    rw [add_zero]
  simp [move,displacement,hl]

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
