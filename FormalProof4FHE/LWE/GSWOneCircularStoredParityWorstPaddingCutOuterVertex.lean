import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutOuterDimension

/-! # A single added vertex in the resampled block witnesses a prediction loss -/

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


omit [NeZero u] in
theorem copy_insert_untouched (j : Edge k) (U : Finset (Fin N)) (a : Fin N)
    (t s : Secret k) (X : PairRows) (l : Edge k)
    (h : ¬((l.val.1 = a ∧ l.val.2 ∈ U) ∨ (l.val.2 = a ∧ l.val.1 ∈ U))) :
    (copyView k j (insert a U) t s X).2 l = (copyView k j U t s X).2 l := by
  have hn : l.val.1 ≠ l.val.2 := ne_of_lt l.property
  have he : insidePair k (insert a U) l ↔ insidePair k U l := by
    simp only [insidePair,Finset.mem_insert]
    grind
  have hh : copyPattern k j (insert a U) t s l = copyPattern k j U t s l := by
    simp only [copyPattern,he]
  simp only [copyView,bumpBody,upperTranslate,hh]

private theorem copy_walk (F : Finset (Fin N) → ℝ) (U : Finset (Fin N)) (c : ℝ)
    (h : ∀ S : Finset (Fin N), ∀ a, a ∉ S → insert a S ⊆ U → F S - F (insert a S) ≤ c) :
    F ∅ - F U ≤ U.card * c := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have he := ih (fun R b hb hs ↦ h R b hb (hs.trans (Finset.subset_insert _ _)))
    rw [Finset.card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one]
    linarith only [he,h S a ha (Finset.Subset.refl _)]

noncomputable def vertexMargin (k : ℕ) := outerMargin k / (dimension k : ℝ)

attribute [local irreducible] copyHit strideHit

theorem sensitive_vertex (j : Edge k) (v : Secret k) (g : (Tr) → Bool)
    (U : Finset (Fin N)) (hv : outerProbe k U v) (hs : copySensitive k j v g U.card) :
    ∃ (S : Finset (Fin N)) (a : Fin N), a ∉ S ∧ insert a S ⊆ U ∧
      vertexMargin k < copyHit k j S v g (coarseUnit k) (rootRadius k) -
        copyHit k j (insert a S) v g (coarseUnit k) (rootRadius k) := by
  by_contra! hn
  have he := copy_walk k (fun S ↦ copyHit k j S v g (coarseUnit k) (rootRadius k))
    U (vertexMargin k) hn
  rw [copy_empty] at he
  apply (hs U rfl hv).not_ge
  refine he.trans ?_
  have hc : (U.card : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (show U.card ≤ N by simpa using Finset.card_le_univ U)
  have hp : (0:ℝ) < (N:ℝ) := by exact_mod_cast (show 0 < N by have := dimension_ge k; omega)
  unfold vertexMargin
  refine (mul_le_mul_of_nonneg_right hc
    (show 0 ≤ outerMargin k / (N : ℝ) by unfold outerMargin stepTolerance; positivity)).trans ?_
  rw [mul_div_cancel₀ _ hp.ne']

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
