import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutPivotOrder

/-! # Only the internal suffix can contribute a nonnegligible shift -/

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



namespace Pivot

local notation "Ranking" => Edge k ≃ Fin (Fintype.card (Edge k))
variable (j : Edge k) (π : Edge k ≃ Fin (Fintype.card (Edge k)))


local notation "Tape" => Edge k → Z
variable (f : ShortRows k u × ShortRows k (radixSize k) → Bool) (d b : ℕ)

noncomputable def tailScore (m : ℕ) :=
  ∑ n ∈ Finset.range m, if h : E₀ - m + n < E₀ then
    score k j π f d b ⟨E₀-m+n,h⟩ else 0

theorem tail_eq (m : ℕ) (hm : m ≤ E₀) :
    tailScore k j π f d b m =
      trimGap k (pairEnds k j) j f d b - visible k j π f d b (E₀ - m) := by
  let G := fun n ↦ visible k j π f d b (E₀ - m + n)
  have hh : trimGap k (pairEnds k j) j f d b = G m := by
    simp only [G,Nat.sub_add_cancel hm,end_visible]
  rw [hh]
  change _ = G m - G 0
  rw [← Finset.sum_range_sub G m]
  apply Finset.sum_congr rfl
  intro n hn
  have ht := Finset.mem_range.mp hn
  rw [dite_eq_left (by omega),score_eq]
  simp only [G,Nat.add_assoc]

theorem score_prefix (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (l : Edge i) (σ : Edge i ≃ Fin (Fintype.card (Edge i)))
        (g : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool)
        (U : Finset (Fin (dimension i))) (r : Fin (Fintype.card (Edge i))),
        Amplify.dim i ≤ U.card → LastBlock i σ U → ¬insidePair i U (σ.symm r) →
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {g} (J.eval i) →
        |score i l σ g (coarseUnit i) (rootRadius i) r| ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := prefix_bound hl J
  refine ⟨_,negligible_ofReal_add hε hε,h.mono ?_⟩
  intro i hi' l σ g U r hu ho hn hg
  rw [ho,Equiv.apply_symm_apply,not_le] at hn
  have hb := avoids i l σ U ho
  rw [score_eq]
  exact (abs_sub _ _).trans (add_le_add
    (hi' l σ g U _ hu (earlier i l σ U hn hb) hg)
    (hi' l σ g U _ hu (earlier i l σ U hn.le hb) hg))

end Pivot

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
