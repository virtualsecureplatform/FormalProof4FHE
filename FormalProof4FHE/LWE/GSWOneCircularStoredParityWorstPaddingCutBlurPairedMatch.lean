import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutBlurPairedCoarse

/-! # Simulating side information invariant under paired changes -/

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

variable (a : Layout k m)
local notation "Tests" => Secret k → Secret k → (PairRows) → Bool

def zone (p : Pairing k) := p.left ∪ p.right

theorem exterior_hint (p : Pairing k) (s : Secret k) :
    maskOff k (zone k p) (hint k p s) = maskOff k (zone k p) s := by
  funext i
  by_cases h : i ∈ zone k p
  · simp [maskOff,h]
  have hh := h
  simp only [zone,Finset.mem_union,not_or] at hh
  simp [hint,maskOff,h,hh.1,hh.2,shear]

noncomputable def run (F : Tests) (d b : ℕ) (s z : Secret k) :=
  trial k a (fun _ ↦ F s z) d b s z

noncomputable def prob (F : Tests) (d b : ℕ) :=
  𝔼 s : Secret k, 𝔼 z : Secret k, run k a F d b s z

noncomputable def ideal (F : Tests) :=
  𝔼 s : Secret k, 𝔼 z : Secret k, density (F s z)

noncomputable def branch (F : Tests) (t : Secret k) (d b : ℕ) :=
  𝔼 s : Secret k, run k a F d b s (flip k s t)

noncomputable def baseline (F : Tests) (t : Secret k) :=
  𝔼 s : Secret k, density (F s (flip k s t))

def reads (p : Pairing k) (t : Secret k) (F : Tests) :=
  ∀ s, F s (flip k s t) = F (hint k p s) (flip k (hint k p s) t)

theorem model (p : Pairing k) (t : Secret k) (F : Tests) (d b : ℕ)
    (h : zone k p ⊆ aligned k a t) (hr : reads k p t F) :
    branch k a F t d b =
      coarse k p (fun e _ ↦ plan k a t (maskOff k (zone k p) e))
        (fun e ↦ F e (flip k e t)) d b := by
  unfold branch run trial coarse
  conv_rhs => rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro s _
  conv_rhs => rw [Finset.expect_comm]
  rw [hr s]
  simp only [exterior_hint]
  exact Finset.expect_congr rfl fun x _ ↦ simulate k a (zone k p) s t h d (integerBox k b x)
    (fun X ↦ flag (F (hint k p s) (flip k (hint k p s) t) X = true))

theorem base_eq (p : Pairing k) (t : Secret k) (F : Tests) (hr : reads k p t F) :
    baseline k F t = reference k p (fun e ↦ F e (flip k e t)) :=
  Finset.expect_congr rfl fun s _ ↦ congrArg density (hr s)

end Blur.Binary.Paired

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
