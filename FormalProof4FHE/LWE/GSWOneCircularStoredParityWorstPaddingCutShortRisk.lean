import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutShortProjection

/-! # Transferring simultaneous recovery to the quotient modulus -/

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

omit [NeZero q] in
theorem short_transform (t u : ℕ) (ht : t*q = D*D) (h : q ∣ D*D)
    (C A : Coefficients k) (s : Secret k) (e : Edge k → ℤ) :
    rescaleRows k t C (extendRows k (shortRows k (projectMasks k h A) s e u)) =
      rescaleRows k t C (amplitudeRows k Finset.univ A s (fun j ↦ e j) u) := by
  funext j
  let X := amplitudeRows k Finset.univ A s (fun j ↦ e j) u
  have he : (shortRows k (projectMasks k h A) s e u j).2 =
      ZMod.castHom h (ZMod q) (X j).2 := by
    simp only [shortRows,projectMasks,X,amplitudeRows,omitInternal,labelledRows,
      Finset.mem_univ,true_and,ite_true,map_zero,add_zero,Pi.add_apply,internalMove,
      dotProduct,map_add,map_sum,map_mul,binaryEmbed,apply_ite (ZMod.castHom h (ZMod q)),map_one,map_natCast,map_intCast]
  apply Prod.ext
  · funext i
    exact congrArg (· + lowOffset k t C j i) (multiply_project k t ht h (A j i))
  simp only [rescaleRows,extendRows,he]
  exact multiply_project k t ht h (X j).2

def shortGood (g : ShortRows k q → Secret k) (u b : ℕ) (A : ShortMasks k q) :=
  ∀ (s : Secret k) (e : Edge k → ℤ), (∀ j, (e j).natAbs ≤ b) →
    g (shortRows k A s e u) = s

noncomputable def quotientRisk (g : ShortRows k q → Secret k) (u b : ℕ) :=
  𝔼 A, if shortGood k g u b A then (0:ℝ) else 1

theorem short_risk (t u b : ℕ) (ht : t*q = D*D)
    (C : Coefficients k) (f : System k → Secret k) :
    quotientRisk k (q := q) (f ∘ rescaleRows k t C ∘ extendRows k) u b ≤
      weightRisk k (f ∘ rescaleRows k t C) u b := by
  have h : q ∣ D*D := ⟨t,ht.symm.trans (Nat.mul_comm _ _)⟩
  unfold quotientRisk weightRisk
  rw [← project_average k h]
  apply Finset.expect_le_expect
  intro A _
  by_cases ha : decodesWeight k (f ∘ rescaleRows k t C) u b A
  · have hg : shortGood k (f ∘ rescaleRows k t C ∘ extendRows k) u b
        (projectMasks k h A) := by
      intro s e he
      simp only [Function.comp_apply,short_transform k t u ht h]
      exact ha s _ (fun j ↦ (centeredRepr_intCast_natAbs_le _).trans (he j))
    rw [ite_eq_left hg,ite_eq_left ha]
  rw [ite_eq_right ha]
  split <;> norm_num

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
