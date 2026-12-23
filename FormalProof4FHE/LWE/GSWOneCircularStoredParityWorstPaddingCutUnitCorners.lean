import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutUnitCover

/-! # Testing for possible changes between two opposite corners -/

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

def BetweenCorners (σ : PublicPart k u → Edge k → Bool) (g : (PairRows) → Bool) :=
  ∀ X, ¬topEntry k X → ∀ z,
    (g (corner k (opposite k σ) X) = true → g (bumpBody k X z) = true) ∧
    (g (bumpBody k X z) = true → g (corner k σ X) = true)

noncomputable def cornerAlert (σ : PublicPart k u → Edge k → Bool)
    (g : (PairRows) → Bool) (X : PairRows) :=
  decide (topEntry k X ∨ g (corner k σ X) ≠ g (corner k (opposite k σ) X))

omit [NeZero u] in
theorem corners_cover (σ : PublicPart k u → Edge k → Bool)
    (g : (PairRows) → Bool) (h : BetweenCorners k σ g) :
    CoversBumps k g (cornerAlert k σ g) := by
  intro X z hz
  apply decide_eq_true
  by_cases ht : topEntry k X
  · exact Or.inl ht
  right
  intro he
  have ha := h X ht (fun _ ↦ false)
  rw [bump_zero] at ha
  have hb := h X ht z
  apply hz
  exact Bool.eq_iff_iff.mpr ⟨fun hc ↦ ha.1 (he ▸ hb.2 hc),fun hc ↦ hb.1 (he ▸ ha.2 hc)⟩

theorem alert_density (σ : PublicPart k u → Edge k → Bool)
    (g : (PairRows) → Bool) (h : BetweenCorners k σ g) :
    density (cornerAlert k σ g) ≤ 2*edgeFraction k := by
  let H := g ∘ corner k σ
  let L := g ∘ corner k (opposite k σ)
  have ht (X : PairRows) :
      flag (cornerAlert k σ g X = true) ≤
        flag (H X = true) - flag (L X = true) + 2 * flag (topEntry k X) := by
    by_cases ha : topEntry k X
    · simp only [cornerAlert,ha,true_or,decide_true,flag,ite_true]
      split <;> split <;> norm_num
    have hm : L X = true → H X = true := by
      have he := h X ha (fun _ ↦ false)
      exact he.2 ∘ he.1
    change flag (decide (topEntry k X ∨ H X ≠ L X) = true) ≤ _
    cases hu : H X <;> cases hl : L X <;> simp [hu,hl,ha,flag] at hm ⊢
  refine (Finset.expect_le_expect (fun X _ ↦ ht X)).trans ?_
  rw [Finset.expect_add_distrib,Finset.expect_sub_distrib,← Finset.mul_expect]
  change density H - density L + _ ≤ _
  unfold H L
  rw [corner_density,corner_density,sub_self,zero_add]
  exact mul_le_mul_of_nonneg_left (uniform_top k u) (by norm_num)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
