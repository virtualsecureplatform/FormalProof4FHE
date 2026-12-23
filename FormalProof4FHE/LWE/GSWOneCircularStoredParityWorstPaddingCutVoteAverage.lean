import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutVoteExperiment

/-! # A uniform body shift erases the product correction -/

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


local notation "High" => ShortMasks k D
local notation "Rows" => ShortRows k D
local notation "Vec" => Fin m → Z

local notation "Delta" => Edge k → Z
local notation "Input" => Secret k → (Tr) → ℝ
namespace Blur


theorem trial_average (f : (Tr) → Bool) :
    (𝔼 z : Delta, trial k z (target k f)) =
      𝔼 z : Delta, affineAccept k (bodyPlan k (carryMod k) z) f (coarseUnit k) (rootRadius k) := by
  simp_rw [trial_eq,affineAccept,respond_body,
    Finset.expect_comm (Finset.univ : Finset (Delta))
      (Finset.univ : Finset (ShortMasks k (carryMod k) × High)),
    Finset.expect_comm (Finset.univ : Finset (Delta)) (Finset.univ : Finset (Secret k)),
    Finset.expect_comm (Finset.univ : Finset (Delta))
      (Finset.univ : Finset (Edge k → Fin (2*rootRadius k+1)))]
  apply Finset.expect_congr rfl
  intro A _
  apply Finset.expect_congr rfl
  intro s _
  apply Finset.expect_congr rfl
  intro x _
  apply Fintype.expect_equiv (Equiv.addLeft (productBit k s))
  intro z
  simp [bodyAdd,deletePair,← add_assoc]

private theorem pick_small {α : Type} [Fintype α] [Nonempty α]
    (F G : α → ℝ) (c : ℝ) (h : (𝔼 z, F z) = 𝔼 z, G z)
    (hg : ∀ z, G z ≤ c) : ∃ z, F z ≤ c := by
  obtain ⟨z,_,hz⟩ := Finset.exists_min_image Finset.univ F Finset.univ_nonempty
  refine ⟨z,?_⟩
  calc
    F z = 𝔼 _ : α, F z := (Finset.expect_const Finset.univ_nonempty _).symm
    _ ≤ 𝔼 w, F w := Finset.expect_le_expect hz
    _ = 𝔼 w, G w := h
    _ ≤ 𝔼 _ : α, c := Finset.expect_le_expect fun w _ ↦ hg w
    _ = c := Finset.expect_const Finset.univ_nonempty _

theorem trial_small (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) →
        ∃ z, trial i z (target i f) ≤ density f + ε i := by
  obtain ⟨ε,hε,h⟩ := affine_pseudorandom hl 0 J
  refine ⟨ε,hε,h.mono ?_⟩
  intro i hi f hf
  refine pick_small _ _ _ (trial_average i f) ?_
  intro w
  have ht := hi (bodyPlan i (carryMod i) w) f
    (by rw [Polynomial.eval_zero]; exact flat_plan i _ _ _) hf
  linarith only [(abs_le.mp ht).2]

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
