import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutOuterCoarse

/-! # Product graphs with an independent set of hidden coordinates -/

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


def avoidsInside (U : Finset (Fin N)) (L : Edge k → Bool) : Prop :=
  ∀ j, L j = true → j.val.1 ∉ U ∨ j.val.2 ∉ U

def graphView (L : Edge k → Bool) (s : Secret k) (X : PairRows) :=
  bumpBody k (deletePair k s X) (fun j ↦ L j && productPattern k s j)

def graphTable (U : Finset (Fin N)) (L : Edge k → Bool) (t : Secret k) :
    ShortRows k D := fun j ↦
  if L j then
    if j.val.1 ∈ U then (Pi.single j.val.1 (if t j.val.2 then -1 else 0),0)
    else (Pi.single j.val.2 (if t j.val.1 then -1 else 0),0)
  else (0,0)

omit [NeZero u] in
theorem graph_affine (U : Finset (Fin N)) (L : Edge k → Bool) (s : Secret k)
    (X : PairRows) (h : avoidsInside k U L) :
    graphView k L s X =
      respond k (fun _ ↦ graphTable k U L (maskOff k U s)) s (deletePair k s X) := by
  apply Prod.ext
  · rfl
  funext j
  apply Prod.ext
  · rfl
  cases hl : L j with
  | false => simp [graphView,bumpBody,upperTranslate,respond,planValue,graphTable,hl]
  | true =>
    by_cases ha : j.val.1 ∈ U
    · have hb := (h j hl).resolve_left (not_not.mpr ha)
      cases h1 : s j.val.1 <;> cases h2 : s j.val.2 <;>
        simp [graphView,bumpBody,upperTranslate,respond,planValue,graphTable,hl,ha,hb,
          productPattern,maskOff,dotProduct_single,binaryEmbed,h1,h2]
    cases h1 : s j.val.1 <;> cases h2 : s j.val.2 <;>
      simp [graphView,bumpBody,upperTranslate,respond,planValue,graphTable,hl,ha,
        productPattern,maskOff,dotProduct_single,binaryEmbed,h1,h2]

noncomputable def graphRead (U : Finset (Fin N)) (L : Secret k → Edge k → Bool)
    (G : Secret k → (PairRows) → Bool) (d b : ℕ) :=
  𝔼 A : PairMasks, 𝔼 s : Secret k, 𝔼 x : Edge k → Fin (2*b+1),
    flag (G (maskOff k U s) (graphView k (L (maskOff k U s)) s
      (coarseView k d A s (integerBox k b x))) = true)

theorem graph_upper_of_bound {dim : ℕ → ℕ} (hl : OuterBound dim) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (U : Finset (Fin (dimension i)))
        (L : Secret i → Edge i → Bool)
        (G : Secret i → ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
        U.card = dim i → (∀ t, avoidsInside i U (L t)) →
        (∀ t, Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {G t} (J.eval i)) →
        graphRead i U L G (coarseUnit i) (rootRadius i) ≤ outerDensity i U G + ε i := by
  obtain ⟨ε,hε,h⟩ := outer_coarse_upper_of_bound hl 0 J
  refine ⟨ε,hε,h.mono ?_⟩
  intro i hi' U L G hu hL hg
  simpa only [graphRead,graph_affine i U _ _ _ (hL _),outerCoarse] using!
    hi' U (fun t _ ↦ graphTable i U (L t) t) G hu
      (by rw [Polynomial.eval_zero]; exact fun _ ↦ flat_plan i _ _ _) hg


theorem graph_upper {dim : ℕ → ℕ} (hl : Hard dim) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (U : Finset (Fin (dimension i)))
        (L : Secret i → Edge i → Bool)
        (G : Secret i → ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
        U.card = dim i → (∀ t, avoidsInside i U (L t)) →
        (∀ t, Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {G t} (J.eval i)) →
        graphRead i U L G (coarseUnit i) (rootRadius i) ≤ outerDensity i U G + ε i :=
  graph_upper_of_bound (outer_bound hl) J

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
