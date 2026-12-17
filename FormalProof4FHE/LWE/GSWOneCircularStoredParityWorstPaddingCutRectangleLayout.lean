import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutGeometricCheap

/-! # Orientations as signed copies of the first bit in each pair -/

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

namespace Rectangle

open Blur.Binary.Paired
local notation "Index" => Fin N × Fin N
local notation "Random" => Coin w₀
local notation "Tape" => (Index) → Random
local notation "Offset" => Edge k → Z
local notation "Mask" => Fin N → Z

variable (p a : Pairing k)

def base (i : Fin N) := if i ∈ p.right then p.next.symm i else i

def sign (i : Fin N) : Z :=
  if i ∈ p.right then -1 else if i ∈ p.left then 1 else 0

def bit (s : Secret k) (i : Fin N) : Z := binaryEmbed s i

theorem exterior (v s : Secret k) (i : Fin N) (hl : i ∉ a.left) (hr : i ∉ a.right) :
    Fiber.orient k a v s i = v i := by
  simp [Fiber.orient,shear,Fiber.plug,hl,hr]

theorem signed (hl : a.left ⊆ p.left) (he : a.next = p.next)
    (v : Secret k) (hv : Fiber.mixed k a v) (i : Fin N) :
    ∃ c : Z, ∀ s, bit k (Fiber.orient k a v s) i =
      c + sign k p i * bit k (Fiber.orient k a v s) (base k p i) := by
  by_cases hr : i ∈ p.right
  · have ht := before k p i hr
    have hn : i ∉ a.left := fun h ↦ Finset.disjoint_right.mp p.sep hr (hl h)
    by_cases ha : i ∈ a.right
    · obtain ⟨j,rfl⟩ := a.next.surjective i
      have hj := (a.link _).mp ha
      refine ⟨1,fun s ↦ ?_⟩
      have hb : base k p (a.next j) = j := by rw [base,ite_eq_left hr,he,Equiv.symm_apply_apply]
      simp only [bit,sign,ite_eq_left hr,hb,binaryEmbed,Fiber.on_right k a v hv s j hj,
        Fiber.on_left k a v s j hj]
      cases s j <;> simp
    have hx : p.next.symm i ∉ a.left := by
      rw [← he]
      exact fun h ↦ ha (by simpa using (a.link _).mpr h)
    have hy : p.next.symm i ∉ a.right := by
      intro h
      have hq := before k a _ h
      rw [he] at hq
      have h' : p.next.symm i ∈ p.right := by simpa using (p.link _).mpr (hl hq)
      exact left_only k p _ ht h'
    refine ⟨bit k v i + bit k v (p.next.symm i),fun s ↦ ?_⟩
    cases hbit : v (p.next.symm i) <;> simp [hbit,base,hr,sign,bit,binaryEmbed,exterior k a v s i hn ha,exterior k a v s _ hx hy]
  by_cases hi' : i ∈ p.left
  · exact ⟨0,fun _ ↦ by simp [base,hr,sign,hi']⟩
  have hx : i ∉ a.left := fun h ↦ hi' (hl h)
  have hy : i ∉ a.right := by
    intro h
    have hq := before k a _ h
    rw [he] at hq
    exact hr (by simpa using (p.link _).mpr (hl hq))
  exact ⟨bit k v i,fun s ↦ by simp [sign,hr,hi',bit,binaryEmbed,exterior k a v s _ hx hy]⟩

end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
