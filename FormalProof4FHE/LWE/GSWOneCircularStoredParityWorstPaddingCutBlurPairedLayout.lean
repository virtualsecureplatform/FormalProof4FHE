import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutBlurBinaryGroups

/-! # Disjoint pairs with a disclosed XOR and one hidden orientation -/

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

structure Pairing where
  left : Finset (Fin N)
  right : Finset (Fin N)
  sep : Disjoint left right
  next : Equiv.Perm (Fin N)
  link : ∀ i, next i ∈ right ↔ i ∈ left

variable (p : Pairing k)

def shear (x : Secret k) : Secret k :=
  fun i ↦ if i ∈ p.right then x i ^^ x (p.next.symm i) else x i

theorem before (i : Fin N) (h : i ∈ p.right) : p.next.symm i ∈ p.left :=
  (p.link _).mp (by simpa using h)

theorem left_only (i : Fin N) (h : i ∈ p.left) : i ∉ p.right :=
  Finset.disjoint_left.mp p.sep h

theorem twice : Function.Involutive (shear k p) := by
  intro x
  funext i
  by_cases h : i ∈ p.right
  · simp [shear,h,left_only k p _ (before k p i h)]
  simp [shear,h]

def hint (y : Secret k) := maskOff k p.left (shear k p y)

theorem fold_pair {G : Type} [AddCommMonoid G] (F : Fin N → G) :
    ∑ i, F i = (∑ i ∈ p.left, (F i + F (p.next i))) +
      ∑ i ∈ (p.left ∪ p.right)ᶜ, F i := by
  rw [Finset.sum_add_distrib,← Finset.sum_add_sum_compl (p.left ∪ p.right) F,
    Finset.sum_union p.sep]
  have he : ∑ i ∈ p.left, F (p.next i) = ∑ i ∈ p.right, F i := by
    apply Finset.sum_bij (fun i _ ↦ p.next i)
    · exact fun i hi' ↦ (p.link i).mpr hi'
    · exact fun _ _ _ _ he ↦ p.next.injective he
    · exact fun i hi' ↦ ⟨_,before k p i hi',p.next.apply_symm_apply _⟩
    · exact fun _ _ ↦ rfl
  rw [he]

end Blur.Binary.Paired

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
