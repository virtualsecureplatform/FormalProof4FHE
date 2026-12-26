import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutBlurFiberGenuine

/-! # A local sufficient condition on opposite-bit pairs -/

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

def Local : Prop :=
  ∀ J : Polynomial ℕ, ∃ R : Polynomial ℕ, ∀ᶠ i in atTop,
    ∀ f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool,
      Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) →
      ∃ p : Pairing i, 4 * Amplify.dim i ≤ p.left.card ∧
        ∀ (q : Pairing i) (v : Secret i), q.left.card = Amplify.dim i →
          q.left ⊆ p.left → q.next = p.next → mixed i q v →
          ∃ c : Secret i, 1 ≤ (((R.eval i : ℕ) : ℝ) + 1) *
            (reject i q v f (coarseUnit i) (rootRadius i) +
             score i q v c f (coarseUnit i) (rootRadius i))

attribute [local irreducible] reject genuineReject score density

theorem transfer (p : Pairing k) (hp : 4 * Amplify.dim k ≤ p.left.card)
    (f : (PairRows) → Bool) (d b : ℕ) (r y : ℝ) (hr : 1 ≤ r) (hy : 0 ≤ y)
    (h : ∀ (q : Pairing k) (v : Secret k), q.left.card = Amplify.dim k →
      q.left ⊆ p.left → q.next = p.next → mixed k q v →
      1 ≤ r * (reject k q v f d b + y)) :
    1 ≤ r * (genuineReject k f d b + y + Real.exp (-(k+1:ℝ))) := by
  have ht : 0 < r := by linarith
  by_contra! hn
  rw [← lt_div_iff₀' ht] at hn
  have he : 1/r ≤ 1 := (div_le_iff₀ ht).mpr (by linarith)
  obtain ⟨q,v,hq,hl,hs,hv,hb⟩ := good k p hp f d b (1/r-y) (by linarith) (by linarith)
  have hh := (div_le_iff₀' ht).mpr (h q v hq hl hs hv)
  linarith

theorem circular_of_local (hl : Hard dimension) (hs : Local) : Circular := by
  apply circular_of_weak_density hl
  intro J
  obtain ⟨R,hR⟩ := hs J
  obtain ⟨ε,hε,h⟩ := upper hl J
  have hm : negligible (fun i ↦ ENNReal.ofReal (max (ε i) 0)) := by simpa using hε
  have ht := negligible_ofReal_add hm
    Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Edges.Density.Balance.threshold
  refine ⟨2*(R+1),?_⟩
  filter_upwards [hR,h,eventually_small (scaled (2*(R+1)) ht)] with i hi' hb he
  intro f hf
  obtain ⟨p,hp,ha⟩ := hi' f hf
  have hd : 0 ≤ density f := by
    unfold density
    apply Finset.expect_nonneg
    intro X _
    unfold flag
    split <;> norm_num
  have hh := transfer i p hp f (coarseUnit i) (rootRadius i) (((R.eval i : ℕ) : ℝ)+1)
    (density f + max (ε i) 0) (by simp) (add_nonneg hd (le_max_right _ _)) (by
      intro q v hq hx hn hv
      obtain ⟨c,hc⟩ := ha q v hq hx hn hv
      exact hc.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        ((hb q v c f hq hv hf).trans (add_le_add le_rfl (le_max_left _ _)))) (by positivity)))
  simp only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_ofNat,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at he ⊢
  linarith only [he,hh]

end Fiber
end Blur.Binary.Paired

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
