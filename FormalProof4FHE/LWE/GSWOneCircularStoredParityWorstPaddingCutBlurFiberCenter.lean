import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutBlurFiberCarry

/-! # Signed perturbations relative to a fixed secret -/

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

def mixed := ∀ i ∈ p.right, v i = true

theorem on_left (s : Secret k) (i : Fin N) (hi' : i ∈ p.left) :
    orient k p v s i = s i := by
  simp [orient,shear,plug,hi',left_only k p _ hi']

theorem on_right (hv : mixed k p v) (s : Secret k) (i : Fin N) (hi' : i ∈ p.left) :
    orient k p v s (p.next i) = !(s i) := by
  have hr := (p.link i).mpr hi'
  have hn := Finset.disjoint_right.mp p.sep hr
  simp [orient,shear,plug,hi',hr,hn,hv _ hr]

theorem nonzero (hv : mixed k p v) (hp : p.left.card = Amplify.dim k) (s : Secret k) :
    orient k p v s ≠ fun _ ↦ false := by
  have hd := dim_lower k
  obtain ⟨i,hi'⟩ := Finset.card_pos.mp (show 0 < p.left.card by omega)
  intro h
  have h₁ := on_left k p v s i hi'
  have h₂ := on_right k p v hv s i hi'
  rw [h] at h₁ h₂
  simp [← h₁] at h₂

noncomputable def layout := canonical k (zone k p)

noncomputable def shifted (c s : Secret k) (X : PairRows) :=
  let a := layout k p
  move k a (secretOffset k a s + -secretOffset k a c) X

omit [NeZero u] in
theorem self (c : Secret k) (X : PairRows) : shifted k p c c X = X := by
  refine Prod.ext rfl ?_
  funext l
  simp [shifted,move,displacement]

noncomputable def score (c : Secret k) (f : (PairRows) → Bool) (d b : ℕ) :=
  𝔼 s : Secret k, 𝔼 x : Edge k → Fin (2*b+1), 𝔼 A : PairMasks,
    flag (f (shifted k p c (orient k p v s)
      (coarseView k d A (orient k p v s) (integerBox k b x))) = true)

theorem model (c : Secret k) (f : (PairRows) → Bool) (d b : ℕ) :
    score k p v c f d b =
      coarse k p v (fun _ ↦ table k (layout k p) (-secretOffset k (layout k p) c)
        (maskOff k (zone k p) v)) f d b := by
  unfold score coarse
  conv_rhs => rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro s _
  conv_rhs => rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro x _
  rw [← exterior k p v s]
  exact actual_mean k (layout k p) (orient k p v s) _ d (integerBox k b x)
    (fun X ↦ flag (f X = true))

end Fiber
end Blur.Binary.Paired

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
