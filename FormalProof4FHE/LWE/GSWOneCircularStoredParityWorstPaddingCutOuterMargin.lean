import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutOuterParity

/-! # Parity security for exterior-indexed affine replacements -/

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


noncomputable def outerHit (U : Finset (Fin N)) (P : Secret k → LowPlan k u)
    (v : Secret k) (g : (PairRows) → Bool) (d b : ℕ) :=
  𝔼 A : PairMasks, 𝔼 s : Secret k, 𝔼 x : Edge k → Fin (2*b+1),
    flag (g (respond k (P (maskOff k U s)) s
      (deletePair k s (coarseView k d A s (integerBox k b x)))) = trialEven k s v)

theorem outer_parity_upper_of_bound {dim : ℕ → ℕ} (hl : OuterBound dim) (K J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (U : Finset (Fin (dimension i)))
        (P : Secret i → LowPlan i (carryMod i)) (v : Secret i)
        (g : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
        U.card = dim i → outerProbe i U v →
        (∀ t, PlanSize i (lowLength i) (upperLength i) (K.eval i) (P t)) →
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {g} (J.eval i) →
        outerHit i U P v g (coarseUnit i) (rootRadius i) ≤ 1/2 + ε i := by
  obtain ⟨ε,hε,h⟩ := outer_coarse_upper_of_bound hl K (J+1)
  refine ⟨ε,hε,h.mono ?_⟩
  intro i hi' U P v g hu hv hp hg
  have hh := hi' U P (fun t X ↦ decide (g X = trialEven i t v)) hu hp (by
    intro t
    rw [Polynomial.eval_add,Polynomial.eval_one]
    exact combine hg (Builds.constant _ false) (fun x _ ↦ decide (x = trialEven i t v)))
  rw [fair_density i U _ (outer_parity_fair i U v hv) g] at hh
  simpa only [outerCoarse,outerHit,trial_mask i U v hv,decide_eq_true_eq] using hh

theorem outer_parity_upper {dim : ℕ → ℕ} (hl : Hard dim) (K J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (U : Finset (Fin (dimension i)))
        (P : Secret i → LowPlan i (carryMod i)) (v : Secret i)
        (g : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
        U.card = dim i → outerProbe i U v →
        (∀ t, PlanSize i (lowLength i) (upperLength i) (K.eval i) (P t)) →
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {g} (J.eval i) →
        outerHit i U P v g (coarseUnit i) (rootRadius i) ≤ 1/2 + ε i :=
  outer_parity_upper_of_bound (outer_bound hl) K J

noncomputable def outerMargin (k : ℕ) := stepTolerance k / (16 * upperLength k)

theorem outer_small {ε : ℕ → ℝ} (he : negligible (fun i ↦ ENNReal.ofReal (ε i))) :
    ∀ᶠ i in atTop, ε i ≤ outerMargin i := by
  let e := size * size
  let p : Polynomial ℕ := 4 * (e * (2 * (2 * e)) + 1) * (16 * (2 * (Polynomial.X + 1)))
  filter_upwards [eventually_small (scaled p he)] with i hi'
  have hc : Fintype.card (Edge i) ≤ dimension i * dimension i := by
    simpa only [Fintype.card_prod,Fintype.card_fin] using
      (Fintype.card_le_of_injective (Subtype.val : Edge i → Fin (dimension i) × Fin (dimension i))
        Subtype.val_injective)
  rw [outerMargin,stepTolerance,div_div]
  have hp : 0 < upperLength i := by unfold upperLength; positivity
  have hh : 4 * (((Fintype.card (Edge i) * (2*(2*Fintype.card (Edge i))) : ℕ) : ℝ) + 1) *
      (16 * (upperLength i : ℝ)) ≤ ((p.eval i : ℕ) : ℝ) := by
    simp only [p,e,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,
      Polynomial.eval_one,Polynomial.eval_X,size_eq,upperLength,Nat.cast_mul,
      Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    gcongr <;> exact_mod_cast hc
  rw [le_div_iff₀ (by positivity)]
  rcases le_total (ε i) 0 with h | h
  · exact (mul_nonpos_of_nonpos_of_nonneg h (by positivity)).trans zero_le_one
  exact (mul_le_mul_of_nonneg_left hh h).trans (by rw [mul_comm]; exact hi'.le)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
