import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutPenaltyTable

/-! # Prediction on graphs with affine entries off the graph -/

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

noncomputable def mixedHit (L : Edges) (Y : Table) (v : Secret k) (g : (Tr) → Bool) :=
  𝔼 A : ShortMasks k (carryMod k) × ShortMasks k D, 𝔼 s : Secret k,
    𝔼 x : Edge k → Fin (2*rootRadius k+1),
      flag (g (mixedView k L Y s (coarseView k (coarseUnit k) A s
        (integerBox k (rootRadius k) x))) = trialEven k s v)

theorem mixed_initial (j : Edge k) (v : Secret k) (g : (Tr) → Bool) :
    mixedHit k (freeEdges k j) 0 v g =
      strideHit k j (bitWeights k v) g (coarseUnit k) (rootRadius k) := by
  simp only [mixedHit,mixed_start,strideHit,trialEven]

def MixedBound (c : ℕ) :=
  ∀ (U : Finset (Fin N)) (L : Edges) (Y : Table) (v : Secret k) (g : (Tr) → Bool),
    U.card = hiddenSize k → independentOn k U L → outerProbe k U v →
    Builds (Src) {g} c → mixedHit k L Y v g ≤ 1/2 + outerMargin k

theorem mixed_bound (hl : Hard dimension) (J : Polynomial ℕ) :
    ∀ᶠ i in atTop, MixedBound i (J.eval i) := by
  obtain ⟨ε,hε,h⟩ := outer_parity_upper_of_bound (sub_outer hl) 0 J
  filter_upwards [h,outer_small hε] with i hi hm
  intro U L Y v g hu hL hv hg
  refine le_trans ?_ (add_le_add le_rfl hm)
  simpa only [mixedHit,mixed_affine i U L Y _ _ hL,outerHit] using!
    hi U (fun t _ ↦ mixedTable i U L Y t) v g hu hv
      (by rw [Polynomial.eval_zero]; exact fun _ ↦ flat_plan i _ _ _) hg

noncomputable def edgePrice (i : ℕ) : ℝ :=
  outerMargin i / (Fintype.card (Edge i) + 1 : ℝ)

theorem price_positive : 0 < edgePrice k := by
  unfold edgePrice outerMargin stepTolerance upperLength
  positivity

theorem price_total (L : Edges) : edgePrice k * L.card ≤ outerMargin k := by
  have h : (L.card : ℝ) ≤ (E₀ : ℝ) + 1 :=
    le_trans (by exact_mod_cast Finset.card_le_univ L : (L.card : ℝ) ≤ (E₀ : ℝ)) (by linarith)
  refine (mul_le_mul_of_nonneg_left h (price_positive k).le).trans ?_
  rw [edgePrice,div_mul_cancel₀ _ (by positivity)]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
