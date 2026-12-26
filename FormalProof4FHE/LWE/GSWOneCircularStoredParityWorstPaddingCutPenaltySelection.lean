import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutPenaltyScore

/-! # One graph where every deletion reduces prediction success -/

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


local notation "Table" => ShortRows k D
local notation "Edges" => Finset (Edge k)

def charges (L : Edges) (Y : Table) (v : Secret k) (g : (Tr) → Bool) : Prop :=
  ∀ B ⊆ L, ∀ W : Table,
    edgePrice k * (B.card : ℝ) ≤ mixedHit k L Y v g - mixedHit k (L \ B) W v g

private theorem maximize_charges {α β : Type} [DecidableEq α] [Fintype β]
    (A : Finset α) (y : β) (F : Finset α → β → ℝ) (p m : ℝ)
    (hp : 0 ≤ p) (hc : p * A.card ≤ m) (ht : 1/2 + 2*m < F A y) :
    ∃ (L : Finset α) (Y : β), L ⊆ A ∧ 1/2 + m < F L Y ∧
      ∀ B ⊆ L, ∀ W, p * B.card ≤ F L Y - F (L \ B) W := by
  let pool := A.powerset ×ˢ (Finset.univ : Finset β)
  let score := fun z : Finset α × β ↦ F z.1 z.2 - p * z.1.card
  have hi : (A,y) ∈ pool := by simp [pool]
  obtain ⟨⟨L,Y⟩,hm,hmax⟩ := Finset.exists_max_image pool score ⟨_,hi⟩
  have hl := Finset.mem_powerset.mp (Finset.mem_product.mp hm).1
  refine ⟨L,Y,hl,?_,?_⟩
  · have h := hmax _ hi
    simp only [score] at h
    linarith only [h,ht,hc,mul_nonneg hp (Nat.cast_nonneg (α := ℝ) L.card)]
  intro B hb W
  have h := hmax (L \ B,W) (Finset.mem_product.mpr
    ⟨Finset.mem_powerset.mpr (Finset.sdiff_subset.trans hl),Finset.mem_univ _⟩)
  simp only [score,Finset.card_sdiff_of_subset hb,Nat.cast_sub (Finset.card_le_card hb)] at h
  linarith only [h]

attribute [local irreducible] strideHit mixedHit

theorem select_graph (j : Edge k) (v : Secret k) (g : (Tr) → Bool)
    (ht : strideThreshold k < strideHit k j (bitWeights k v) g (coarseUnit k) (rootRadius k)) :
    ∃ (L : Edges) (Y : Table), L ⊆ freeEdges k j ∧
      1/2 + outerMargin k < mixedHit k L Y v g ∧ charges k L Y v g := by
  refine maximize_charges (freeEdges k j) 0 (fun L Y ↦ mixedHit k L Y v g)
    _ _ (price_positive k).le (price_total k _) ?_
  rw [mixed_initial]
  have hd : strideThreshold k = 1/2 + 2*outerMargin k := by
    unfold strideThreshold outerMargin
    ring
  rwa [← hd]

def coversParity (L : Edges) (v : Secret k) :=
  ∀ U : Finset (Fin N), U.card = hiddenSize k → outerProbe k U v →
    ∃ l ∈ L, insidePair k U l

theorem covers_of_high {c : ℕ} (hm : MixedBound k c) (L : Edges) (Y : Table)
    (v : Secret k) (g : (Tr) → Bool) (hg : Builds (Src) {g} c)
    (ht : 1/2 + outerMargin k < mixedHit k L Y v g) : coversParity k L v := by
  intro U hu hv
  by_contra! h
  apply ht.not_ge
  apply hm U L Y v g hu _ hv hg
  intro l hl
  exact not_and_or.mp (h l hl)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
