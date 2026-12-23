import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutBlurFiberSelect

/-! # From arbitrary mixed pairs to the uniform secret -/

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

theorem average (p : Pairing k) (hp : 4 * Amplify.dim k ≤ p.left.card)
    (g : Secret k → ℝ) (hg : ∀ x, 0 ≤ g x) (r : ℝ) (hr : r ≤ 1)
    (h : ∀ (q : Pairing k) (v : Secret k), q.left.card = Amplify.dim k →
      q.left ⊆ p.left → q.next = p.next → mixed k q v → r ≤ 𝔼 s, g (orient k q v s)) :
    r ≤ (𝔼 s, g s) + Real.exp (-(k+1:ℝ)) := by
  refine le_trans ?_ (add_le_add le_rfl (tail k p hp))
  rw [← mean k p g,← Finset.expect_add_distrib]
  apply Finset.le_expect Finset.univ_nonempty
  intro w _
  by_cases hw : (pool k p w).card < Amplify.dim k
  · rw [flag,ite_eq_left hw]
    exact hr.trans (le_add_of_nonneg_left (Finset.expect_nonneg fun _ _ ↦ hg _))
  rw [flag,ite_eq_right hw,add_zero]
  obtain ⟨q,hq,hl,he,hv⟩ := restrict k p w (not_lt.mp hw)
  rw [← refresh k q (fun s ↦ g (orient k p w s))]
  apply Finset.le_expect Finset.univ_nonempty
  intro s _
  simp only [nest k p q hl he]
  exact h q _ hq hl he (hv s)

theorem large (hk : 9 * Amplify.dim k ≤ N) :
    ∃ p : Pairing k, 4 * Amplify.dim k ≤ p.left.card := by
  obtain ⟨p,hp,_⟩ := Paired.select k Finset.univ (fun _ ↦ (0 : Fin 1))
    (4 * Amplify.dim k) (by
      have hd := dim_lower k
      rw [Finset.card_univ,Fintype.card_fin]
      omega)
  exact ⟨p,hp.ge⟩

end Fiber
end Blur.Binary.Paired

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
