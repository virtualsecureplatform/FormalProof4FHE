import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutBlurBinarySecurity

/-! # Randomizing an arbitrary subset of the mask groups -/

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

variable (B : Finset (Fin (dimension k)))

def patch (s t : Secret k) : Secret k := fun j ↦ if j ∈ B then t j else s j

theorem flip_patch (s t : Secret k) :
    flip k s (patch k B s t) = bits k B (flip k s t) := by
  funext i
  by_cases hi' : i ∈ B <;> simp [flip,patch,bits,hi']

theorem patch_known (s t : Secret k) (h : U ⊆ B) :
    patch k B s t = patch k B (maskOff k U s) t := by
  funext i
  by_cases hi' : i ∈ B
  · simp [patch,hi']
  have hu : i ∉ U := fun hh ↦ hi' (h hh)
  simp [patch,maskOff,hu]

theorem patch_aligned (s t : Secret k) (hb : B ⊆ a.U)
    (h : U ⊆ aligned k (canonical k B) t) : U ⊆ aligned k a (patch k B s t) := by
  intro i hi'
  obtain ⟨hiB,ht⟩ := Finset.mem_filter.mp (h hi')
  change i ∈ B at hiB
  exact Finset.mem_filter.mpr ⟨hb hiB,by simp [patch,hiB,ht]⟩

noncomputable def patchedPlan (t e : Secret k) := plan k a (patch k B e t) e

theorem partial_model (f : (PairRows) → Bool) (d b : ℕ) (t : Secret k) (hb : B ⊆ a.U)
    (h : U ⊆ aligned k (canonical k B) t) :
    (𝔼 s, trial k a (fun _ ↦ f) d b s (bits k B (flip k s t))) =
      outerCoarse k U (fun e _ ↦ patchedPlan k a B t e) (fun _ ↦ f) d b := by
  have hu : U ⊆ B := fun _ hi' ↦ (Finset.mem_filter.mp (h hi')).1
  unfold trial outerCoarse
  conv_rhs => rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro s _
  conv_rhs => rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro x _
  have hh := simulate k a U s _ (patch_aligned k a U B s t hb h) d (integerBox k b x)
    (fun X ↦ flag (f X = true))
  rw [flip_patch,patch_known k U B s t hu] at hh
  exact hh

end Blur.Binary

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
