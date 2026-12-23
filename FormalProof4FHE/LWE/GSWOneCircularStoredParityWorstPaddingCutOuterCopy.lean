import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutOuterMargin

/-! # Replacing just the internal products by one independent copy -/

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


def insidePair (U : Finset (Fin N)) (l : Edge k) :=
  l.val.1 ∈ U ∧ l.val.2 ∈ U

noncomputable def copyPattern (j : Edge k) (U : Finset (Fin N)) (t s : Secret k)
    (l : Edge k) : Bool :=
  if touchesPins k (pairEnds k j) l then false
  else if insidePair k U l then productPattern k t l else productPattern k s l

noncomputable def copyView (j : Edge k) (U : Finset (Fin N)) (t s : Secret k) (X : PairRows) :=
  bumpBody k (deletePair k s X) (copyPattern k j U t s)

noncomputable def copyTable (j : Edge k) (U : Finset (Fin N)) (t e : Secret k) :
    ShortRows k D := fun l ↦
  if touchesPins k (pairEnds k j) l then (0,0)
  else if insidePair k U l then (0,if productPattern k t l then 1 else 0)
  else graphTable k U (fun _ ↦ true) e l

omit [NeZero u] in
theorem copy_affine (j : Edge k) (U : Finset (Fin N)) (t s : Secret k) (X : PairRows) :
    copyView k j U t s X =
      respond k (fun _ ↦ copyTable k j U t (maskOff k U s)) s (deletePair k s X) := by
  apply Prod.ext
  · rfl
  funext l
  apply Prod.ext
  · rfl
  by_cases hj : touchesPins k (pairEnds k j) l
  · simp [copyView,bumpBody,upperTranslate,copyPattern,copyTable,respond,planValue,hj]
  by_cases h : insidePair k U l
  · simp [copyView,bumpBody,upperTranslate,copyPattern,copyTable,respond,planValue,hj,h]
  simp only [copyView,bumpBody,upperTranslate,copyPattern,copyTable,respond,planValue,
    ite_eq_right h,ite_eq_right hj]
  by_cases ha : l.val.1 ∈ U
  · have hb : l.val.2 ∉ U := fun hn ↦ h ⟨ha,hn⟩
    cases h1 : s l.val.1 <;> cases h2 : s l.val.2 <;>
      simp [graphTable,ha,hb,productPattern,maskOff,dotProduct_single,binaryEmbed,h1,h2]
  cases h1 : s l.val.1 <;> cases h2 : s l.val.2 <;>
    simp [graphTable,ha,productPattern,maskOff,dotProduct_single,binaryEmbed,h1,h2]

noncomputable def copyHit (j : Edge k) (U : Finset (Fin N)) (v : Secret k)
    (g : (PairRows) → Bool) (d b : ℕ) :=
  𝔼 t : Secret k, 𝔼 A : PairMasks, 𝔼 s : Secret k, 𝔼 x : Edge k → Fin (2*b+1),
    flag (g (copyView k j U t s (coarseView k d A s (integerBox k b x))) = trialEven k s v)

theorem copy_empty (j : Edge k) (v : Secret k) (g : (PairRows) → Bool) (d b : ℕ) :
    copyHit k j ∅ v g d b = strideHit k j (bitWeights k v) g d b := by
  have he (t s : Secret k) : copyPattern k j ∅ t s = othersPattern k (pairEnds k j) s := by
    funext l
    simp [copyPattern,insidePair,othersPattern]
  simp [copyHit,copyView,he,strideHit,trimmed,trialEven]

theorem copy_secure_of_bound {dim : ℕ → ℕ} (hl : OuterBound dim) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (j : Edge i) (U : Finset (Fin (dimension i))) (v : Secret i)
        (g : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
        U.card = dim i → outerProbe i U v →
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {g} (J.eval i) →
        copyHit i j U v g (coarseUnit i) (rootRadius i) ≤ 1/2 + ε i := by
  obtain ⟨ε,hε,h⟩ := outer_parity_upper_of_bound hl 0 J
  refine ⟨ε,hε,h.mono ?_⟩
  intro i hi' j U v g hu hv hg
  apply Finset.expect_le Finset.univ_nonempty
  intro t _
  simpa only [copy_affine,outerHit] using! hi' U (fun e _ ↦ copyTable i j U t e) v g hu hv
    (by rw [Polynomial.eval_zero]; exact fun _ ↦ flat_plan i _ _ _) hg


theorem copy_secure {dim : ℕ → ℕ} (hl : Hard dim) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (j : Edge i) (U : Finset (Fin (dimension i))) (v : Secret i)
        (g : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
        U.card = dim i → outerProbe i U v →
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {g} (J.eval i) →
        copyHit i j U v g (coarseUnit i) (rootRadius i) ≤ 1/2 + ε i :=
  copy_secure_of_bound (outer_bound hl) J

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
