import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutOuterGraph

/-! # Prediction of a balanced exterior predicate on product graphs -/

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


def exteriorFair (U : Finset (Fin N)) (target : Secret k → Bool) :=
  (𝔼 s : Secret k, flag (target (maskOff k U s) = true)) = 1/2

noncomputable def graphGuess (U : Finset (Fin N)) (L : Secret k → Edge k → Bool)
    (target : Secret k → Bool) (g : (PairRows) → Bool) (d b : ℕ) :=
  𝔼 A : PairMasks, 𝔼 s : Secret k, 𝔼 x : Edge k → Fin (2*b+1),
    flag (g (graphView k (L (maskOff k U s)) s (coarseView k d A s (integerBox k b x))) =
      target (maskOff k U s))

theorem fair_density {α : Type} [Fintype α] [Nonempty α] (U : Finset (Fin N))
    (target : Secret k → Bool) (ht : exteriorFair k U target) (g : α → Bool) :
    outerDensity k U (fun t X ↦ decide (g X = target t)) = 1/2 := by
  have he (t : Secret k) : density (fun X ↦ decide (g X = target t)) =
      (1-density g) + flag (target t = true) * (2*density g-1) := by
    cases h : target t
    · have hx : (fun X ↦ decide (g X = false)) = fun X ↦ !(g X) := by
        funext X
        cases g X <;> rfl
      rw [hx]
      simp only [flag,Bool.false_eq_true,ite_false,zero_mul,add_zero]
      linarith only [density_not g]
    have hx : (fun X ↦ decide (g X = true)) = g := by
      funext X
      cases g X <;> rfl
    rw [hx]
    simp only [flag,ite_true,one_mul]
    ring
  unfold exteriorFair at ht
  simp only [outerDensity,he,Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,
    ← Finset.expect_mul,ht]
  ring

theorem graph_predict_of_bound {dim : ℕ → ℕ} (hl : OuterBound dim) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (U : Finset (Fin (dimension i)))
        (L : Secret i → Edge i → Bool) (target : Secret i → Bool)
        (g : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
        U.card = dim i → (∀ t, avoidsInside i U (L t)) → exteriorFair i U target →
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {g} (J.eval i) →
        graphGuess i U L target g (coarseUnit i) (rootRadius i) ≤ 1/2 + ε i := by
  obtain ⟨ε,hε,h⟩ := graph_upper_of_bound hl (J+1)
  refine ⟨ε,hε,h.mono ?_⟩
  intro i hi' U L target g hu hL ht hg
  have hh := hi' U L (fun t X ↦ decide (g X = target t)) hu hL (by
    intro t
    rw [Polynomial.eval_add,Polynomial.eval_one]
    exact combine hg (Builds.constant _ false) (fun x _ ↦ decide (x = target t)))
  rw [fair_density i U target ht g] at hh
  simpa only [graphGuess,graphRead,decide_eq_true_eq] using hh


theorem graph_predict {dim : ℕ → ℕ} (hl : Hard dim) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (U : Finset (Fin (dimension i)))
        (L : Secret i → Edge i → Bool) (target : Secret i → Bool)
        (g : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
        U.card = dim i → (∀ t, avoidsInside i U (L t)) → exteriorFair i U target →
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {g} (J.eval i) →
        graphGuess i U L target g (coarseUnit i) (rootRadius i) ≤ 1/2 + ε i :=
  graph_predict_of_bound (outer_bound hl) J

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
