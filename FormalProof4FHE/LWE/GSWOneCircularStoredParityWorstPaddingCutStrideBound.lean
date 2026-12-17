import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutStrideCircuit

/-! # A bound for general predictors of agreement on the blinded transcript -/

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


noncomputable def withBlind (j : Edge k) (d b r : ℕ) (G : (PairRows) → Secret k → ℝ) :=
  𝔼 V, withTrim k j d b (fun X s ↦ G (strideBlind k j (2^r) V X) s)

noncomputable def prefixHit (j : Edge k) (d b r : ℕ) (v w : Secret k) (g : (PairRows) → Bool) :=
  withBlind k j d b r (fun X s ↦ flag (g X = decide (trialEven k s v = trialEven k s w)))

theorem blind_average {α : Type} [Fintype α] (j : Edge k) (d b r : ℕ)
    (G : α → (PairRows) → Secret k → ℝ) :
    (𝔼 t, withBlind k j d b r (G t)) = withBlind k j d b r (fun X s ↦ 𝔼 t, G t X s) := by
  unfold withBlind
  rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro V _
  rw [trim_average]

theorem erased_eq_prefix (j : Edge k) (f : (PairRows) → Bool) (d b r : ℕ) :
    erasedHit k j f d b r =
      𝔼 v, 𝔼 t, 𝔼 c, 𝔼 h, 𝔼 w, 𝔼 z, 𝔼 l, 𝔼 p, prefixHit k j d b r v w
        (fun X ↦ decide (strideTrial k j f (2^r) X v t c h =
          strideTrial k j f (2^r) X w z l p)) := by
  change withBlind k j d b r (agreeHit k j f (2^r)) = _
  simp only [prefixHit,blind_average,decide_eq_decide]
  rfl

theorem prefix_upper (hk : 1 ≤ k) (j : Edge k) (f : (Tr) → Bool)
    (J : Polynomial ℕ) (hf : Builds Src {f} (J.eval k)) (d b r : ℕ)
    (P : Secret k → Secret k → ℝ)
    (h : ∀ v w, ∀ g : (Tr) → Bool, Builds Src {g} ((agreementBudget J).eval k) →
      prefixHit k j d b r v w g ≤ P v w) :
    erasedHit k j f d b r ≤ 𝔼 v, 𝔼 w, P v w := by
  rw [erased_eq_prefix]
  refine Finset.expect_le_expect fun v _ ↦ Finset.expect_le Finset.univ_nonempty fun t _ ↦
    Finset.expect_le Finset.univ_nonempty fun c _ ↦
    Finset.expect_le Finset.univ_nonempty fun h' _ ↦
    Finset.expect_le_expect fun w _ ↦ Finset.expect_le Finset.univ_nonempty fun z _ ↦
    Finset.expect_le Finset.univ_nonempty fun l _ ↦
    Finset.expect_le Finset.univ_nonempty fun p _ ↦ ?_
  exact h v w _ (agree_gates k hk j f J hf _ v w t z c h' l p)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
