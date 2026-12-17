import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixStrength
import FormalProof4FHE.LWE.GSWOneCircularSwitchActive

/-! # Concentration of the binary measurements for a fixed seed -/

open OracleComp Matrix FormalProof4FHE.LWE
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Triangle.FreeMask.Extract (size shift binary_cost)
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Lossy (check noise small flood)

variable (k : ℕ)
local notation "N" => dimension k
local notation "D" => size k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Table k
local notation "HType" => Matrix (Fin D) (Fin M) R
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "MP" => matrixMaskProblem N D M (RecursiveQuadraticParameters.narrow k)
local notation "Z" => matrixErrorSampler N M (RecursiveQuadraticParameters.narrow k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
variable (I : Fin (count k) → Bool) (f : Guess k)


open Correction.Affine.Lossy.Gates
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic



open GSWMixedStoredView
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
open Correction.Affine.Rigidity.Public (swap)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

local notation "allCols" => (fun _ : Fin M ↦ true)
local notation "secrets" => ($ᵗ Secret k)
local notation "err" => ProbComp.sampleIID M (fresh k)
local notation "sig" => signal (native k) (publicSamples k)
attribute [local instance] response_dim

variable (G : Response k)


variable (s : Secret k)

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Owners.Combined.Active (ones ceiling concentration)
variable (C : Seed k)

def toggles (a : Secret k) : Equiv.Perm (Secret k) where
  toFun b i := xor (b i) (a i)
  invFun b i := xor (b i) (a i)
  left_inv b := by funext i; simp
  right_inv b := by funext i; simp

def highWeight (a : Secret k) := ceiling (scale k) < (ones (toggles k a s)).card

theorem dimension_exact : N = 2 * scale k ^ 5 := by
  simp [dimension,RecursiveFeatureBootstrapParameters.dimension,
    RecursiveFeaturePublicKeyParameters.dimension,binaryDimension]

theorem weight_tail (hk : 1 ≤ k) (a : Secret k) :
    (expectation secrets fun t ↦ if highWeight k t a then (1:ℝ) else 0) ≤ (1/2:ℝ)^k := by
  rw [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  refine le_trans ?_ ((concentration (scale k) (by unfold scale; omega)
    (dimension_exact k)).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (by unfold scale; omega : k ≤ scale k)))
  exact le_of_eq (Fintype.expect_equiv (toggles k a) _ _ fun _ ↦ by unfold highWeight; split_ifs <;> rfl)

def flipAll (a : Secret k) : Secret k := fun i ↦ !(a i)

theorem weight_sum (a : Secret k) :
    (ones (toggles k a s)).card + (ones (toggles k (flipAll k a) s)).card = N := by
  unfold ones
  rw [Finset.card_filter,Finset.card_filter,← Finset.sum_add_distrib]
  have h (i : Fin N) :
      (if toggles k a s i = true then 1 else 0) +
      (if toggles k (flipAll k a) s i = true then 1 else 0) = (1:ℕ) := by
    cases hs : s i <;> cases ha : a i <;> simp [toggles,flipAll,hs,ha]
  simp_rw [h]
  simp

def nearCenter (a : Secret k) :=
  ¬ highWeight k s a ∧ ¬ highWeight k s (flipAll k a)

theorem band (a : Secret k) (h : nearCenter k s a) :
    (ones (toggles k a s)).card ≤ scale k ^ 5 + 2 * D ∧
    scale k ^ 5 ≤ (ones (toggles k a s)).card + 2 * D := by
  have he := weight_sum k s a
  have hd := dimension_exact k
  unfold nearCenter highWeight ceiling at h
  unfold size
  omega

theorem band_loss (hk : 1 ≤ k) (a : Secret k) :
    (expectation secrets fun t ↦ if nearCenter k t a then (0:ℝ) else 1) ≤ 2*(1/2:ℝ)^k := by
  rw [two_mul]
  refine le_trans ?_ (add_le_add (weight_tail k hk a) (weight_tail k hk (flipAll k a)))
  rw [← expectation_add]
  apply Span.mono_E
  intro t
  unfold nearCenter
  split_ifs <;> grind

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
