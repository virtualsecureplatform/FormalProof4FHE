import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutBlurBinaryWalk

/-! # The exact signed cost of forcing a single unit increment -/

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




namespace Blur.Binary

local notation "High" => ShortMasks k D
local notation "Rows" => ShortRows k D
local notation "Vec" => Fin m → Z

variable (a : Layout k m) (U : Finset (Fin (dimension k)))

variable (f : ShortRows k u × ShortRows k (radixSize k) → Bool) (d b : ℕ)


def setBit (S : Finset (Fin N)) (i : Fin N) (z : Secret k) : Secret k :=
  fun j ↦ if j = i then true else bits k S z j

noncomputable def gain (S : Finset (Fin N)) (i : Fin N) :=
  𝔼 z, (value k a f d b (bits k S z) - value k a f d b (setBit k S i z))

theorem two (S : Finset (Fin N)) (i : Fin N) (hi' : i ∉ S)
    (G : Secret k → ℝ) (z : Secret k) :
    G (bits k (insert i S) z) +
      G (bits k (insert i S) (flip k (fun j ↦ decide (j=i)) z)) =
    G (bits k S z) + G (setBit k S i z) := by
  cases hz : z i
  · congr 2 <;> funext j <;> by_cases h : j = i <;> simp [bits,flip,setBit,h,hz,hi']
  rw [add_comm]
  congr 2 <;> funext j <;> by_cases h : j = i <;> simp [bits,flip,setBit,h,hz,hi']

theorem gain_eq (S : Finset (Fin N)) (i : Fin N) (hi' : i ∉ S) :
    gain k a f d b S i = 2*(progress k a f d b S - progress k a f d b (insert i S)) := by
  have hh := Finset.expect_congr (s := Finset.univ) rfl
    (fun z _ ↦ two k S i hi' (value k a f d b) z)
  rw [Finset.expect_add_distrib,Finset.expect_add_distrib,
    ← reindex k (fun j ↦ decide (j=i)) (fun z ↦ value k a f d b (bits k (insert i S) z))] at hh
  rw [gain,Finset.expect_sub_distrib,progress,progress]
  linarith only [hh]

theorem walk (S : Finset (Fin N)) (δ : ℝ)
    (h : ∀ B : Finset (Fin N), ∀ i, i ∉ B → insert i B ⊆ S → gain k a f d b B i ≤ δ) :
    2 * (progress k a f d b ∅ - progress k a f d b S) ≤ S.card * δ := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i B hi' ih =>
    have hh := h B i hi' (Finset.Subset.refl _)
    have ht := ih (fun A j hj ha ↦ h A j hj (ha.trans (Finset.subset_insert _ _)))
    rw [gain_eq k a f d b B i hi'] at hh
    rw [Finset.card_insert_of_notMem hi',Nat.cast_add,Nat.cast_one]
    linarith only [hh,ht]

end Blur.Binary

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
