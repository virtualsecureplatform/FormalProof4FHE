import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutBlurPairedThreshold

/-! # Conditioning on the complete mismatch vector -/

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


def Compatible (C : Finset (Fin N)) (c : Fin N → Fin n) (F : Tests) :=
  ∀ p t, zone k p ⊆ C → same k p c → reads k p t F

theorem average (F : Tests) (d b : ℕ) :
    prob k a F d b = 𝔼 t : Secret k, branch k a F t d b := by
  unfold prob branch
  conv_rhs => rw [Finset.expect_comm]
  exact Finset.expect_congr rfl fun s _ ↦ Binary.reindex k s _

theorem average_ideal (F : Tests) :
    ideal k F = 𝔼 t : Secret k, baseline k F t := by
  unfold ideal baseline
  conv_rhs => rw [Finset.expect_comm]
  exact Finset.expect_congr rfl fun s _ ↦ Binary.reindex k s _

theorem upper (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (m n : ℕ) (a : Layout i m) (C : Finset (Fin (dimension i)))
        (c : Fin (dimension i) → Fin n)
        (F : Secret i → Secret i → ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
        C ⊆ a.U → 12 * Amplify.dim i ≤ C.card → n ≤ Amplify.dim i → Compatible i C c F →
        (∀ s z, Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {F s z} (J.eval i)) →
        prob i a F (coarseUnit i) (rootRadius i) ≤ ideal i F + ε i := by
  obtain ⟨ε,hε,h⟩ := coarse_bound hl 0 J
  have hs : negligible (fun i ↦ ENNReal.ofReal (max (ε i) 0)) := by simpa using hε
  refine ⟨_,negligible_ofReal_add hs
    Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Edges.Density.Balance.threshold,h.mono ?_⟩
  intro i hi' m n a C c F hC ha hn hc hf
  rw [average,average_ideal,← add_assoc]
  refine le_trans ?_ (add_le_add le_rfl (rare i (canonical i C) ha))
  rw [← Finset.expect_const (Finset.univ_nonempty (α := Secret i))
    (max (ε i) 0),← Finset.expect_add_distrib,← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro t _
  by_cases ht : (aligned i (canonical i C) t).card < 3 * Amplify.dim i
  · have hd : 0 ≤ baseline i F t := by
      unfold baseline density
      apply Finset.expect_nonneg
      intro s _
      apply Finset.expect_nonneg
      intro X _
      unfold flag
      split <;> norm_num
    rw [flag,ite_eq_left ht]
    refine le_trans ?_ (le_add_of_nonneg_left (add_nonneg hd (le_max_right _ _)))
    unfold branch run trial
    apply Finset.expect_le Finset.univ_nonempty
    intro s _
    apply Finset.expect_le Finset.univ_nonempty
    intro x _
    apply Finset.expect_le Finset.univ_nonempty
    intro A _
    unfold flag
    split <;> norm_num
  obtain ⟨p,hl',_,hs,hp⟩ := select i (aligned i (canonical i C) t) c (Amplify.dim i) (by omega)
  have hz : zone i p ⊆ C := fun _ h ↦ (Finset.mem_filter.mp (hs h)).1
  have he : zone i p ⊆ aligned i a t :=
    fun _ h ↦ Finset.mem_filter.mpr ⟨hC (hz h),(Finset.mem_filter.mp (hs h)).2⟩
  have hr := hc p t hz hp
  have hb := hi' p (fun e _ ↦ plan i a t (maskOff i (zone i p) e)) (fun e ↦ F e (flip i e t)) hl'
    (by rw [Polynomial.eval_zero]; exact fun _ ↦ flat_plan i _ _ _) (fun _ ↦ hf _ _)
  rw [model i a p t F _ _ he hr,base_eq i p t F hr,flag,ite_eq_right ht,add_zero]
  exact hb.trans (add_le_add le_rfl (le_max_left _ _))

end Blur.Binary.Paired

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
