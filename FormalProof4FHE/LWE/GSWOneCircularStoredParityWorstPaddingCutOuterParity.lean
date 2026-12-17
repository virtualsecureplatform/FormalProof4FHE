import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutOuterGuess

/-! # Every nonempty parity outside the independent set is hidden -/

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


def outerProbe (U : Finset (Fin N)) (v : Secret k) : Prop :=
  (∃ a, v a = true) ∧ (∀ i ∈ U, v i = false)

theorem trial_mask (U : Finset (Fin N)) (v : Secret k) (h : outerProbe k U v) (s : Secret k) :
    trialEven k (maskOff k U s) v = trialEven k s v := by
  have he : strideSum k (bitWeights k v) (maskOff k U s) = strideSum k (bitWeights k v) s := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ U
    · simp [bitWeights,h.2 i hi]
    simp [maskOff,hi]
  simp only [trialEven,he]

theorem trial_flip (v : Secret k) (a : Fin N) (ha : v a = true) (s : Secret k) :
    trialEven k (Prediction.toggle a s) v = !(trialEven k s v) := by
  let z := ∑ i ∈ Finset.univ.erase a, if s i then bitWeights k v i else 0
  have hs : strideSum k (bitWeights k v) s = (if s a then 1 else 0) + z := by
    unfold strideSum
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    simp [bitWeights,ha,z]
  have ht : strideSum k (bitWeights k v) (Prediction.toggle a s) =
      (if s a then 0 else 1) + z := by
    unfold strideSum
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    apply congrArg₂ (· + ·)
    · cases hx : s a <;> simp [Prediction.toggle,bitWeights,ha,hx]
    apply Finset.sum_congr rfl
    intro i hi
    simp [Prediction.toggle,(Finset.mem_erase.mp hi).1]
  unfold trialEven
  rw [ht,hs]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not]
  split <;> omega

theorem outer_parity_fair (U : Finset (Fin N)) (v : Secret k) (h : outerProbe k U v) :
    exteriorFair k U (fun t ↦ trialEven k t v) := by
  obtain ⟨a,ha⟩ := h.1
  unfold exteriorFair
  simp only [trial_mask k U v h]
  let F := fun s ↦ trialEven k s v
  have he : density (fun s ↦ !(F s)) = density F := by
    exact Fintype.expect_equiv (Prediction.toggle a) _ _ (fun s ↦ by
      simp only [F,trial_flip k v a ha])
  change density F = 1/2
  linarith only [he,density_not F]

noncomputable def graphParity (U : Finset (Fin N)) (L : Secret k → Edge k → Bool)
    (v : Secret k) (g : (PairRows) → Bool) (d b : ℕ) :=
  𝔼 A : PairMasks, 𝔼 s : Secret k, 𝔼 x : Edge k → Fin (2*b+1),
    flag (g (graphView k (L (maskOff k U s)) s (coarseView k d A s (integerBox k b x))) =
      trialEven k s v)

theorem graph_parity_upper_of_bound {dim : ℕ → ℕ} (hl : OuterBound dim) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (U : Finset (Fin (dimension i)))
        (L : Secret i → Edge i → Bool) (v : Secret i)
        (g : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
        U.card = dim i → (∀ t, avoidsInside i U (L t)) → outerProbe i U v →
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {g} (J.eval i) →
        graphParity i U L v g (coarseUnit i) (rootRadius i) ≤ 1/2 + ε i := by
  obtain ⟨ε,hε,h⟩ := graph_predict_of_bound hl J
  refine ⟨ε,hε,h.mono ?_⟩
  intro i hi' U L v g hu hL hv hg
  simpa only [graphGuess,trial_mask i U v hv,graphParity] using
    hi' U L _ g hu hL (outer_parity_fair i U v hv) hg


theorem graph_parity_upper {dim : ℕ → ℕ} (hl : Hard dim) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (U : Finset (Fin (dimension i)))
        (L : Secret i → Edge i → Bool) (v : Secret i)
        (g : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
        U.card = dim i → (∀ t, avoidsInside i U (L t)) → outerProbe i U v →
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {g} (J.eval i) →
        graphParity i U L v g (coarseUnit i) (rootRadius i) ≤ 1/2 + ε i :=
  graph_parity_upper_of_bound (outer_bound hl) J

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
