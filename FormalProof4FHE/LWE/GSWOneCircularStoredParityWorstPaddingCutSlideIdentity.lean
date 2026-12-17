import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSlideSim

/-! # An exact decomposition of the unit advantage over guessed coordinates -/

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

local notation "Offsets" => Edge k → ℕ

theorem trim_identity (p : Fin m → Fin N) (j : Edge k) (f : (PairRows) → Bool)
    (d b : ℕ) :
    genuineYes k f d b - genuineYes k (f ∘ slide k (Pi.single j 1)) d b =
      ∑ v : Fin m → Bool, 𝔼 R,
        trimGap k p j (f ∘ changeUpper k (fun _ ↦ guessedTable k p v R)) d b := by
  have hr (v : Fin m → Bool) :
      (𝔼 R, trimGap k p j (f ∘ changeUpper k (fun _ ↦ guessedTable k p v R)) d b) =
        𝔼 A : PairMasks, 𝔼 s : Secret k, 𝔼 x : Edge k → Fin (2*b+1),
          if v = readPins k p s then
            unitDifference k j f (coarseView k d A s (integerBox k b x)) else 0 := by
    simp only [← trim_gap_eq]
    rw [Finset.expect_comm]
    apply Finset.expect_congr rfl
    intro A _
    rw [Finset.expect_comm]
    apply Finset.expect_congr rfl
    intro s _
    rw [Finset.expect_comm]
    apply Finset.expect_congr rfl
    intro x _
    exact unit_cancel k j f p v s _
  simp only [hr,← Finset.expect_sum_comm]
  simp [unitDifference,genuineYes,Finset.expect_sub_distrib]

theorem trim_transfer (hk : 1 ≤ k) (p : Fin m → Fin N) (j : Edge k) (J : Polynomial ℕ)
    (f : (Tr) → Bool) (hf : Builds Src {f} (J.eval k))
    (h : ∀ g : (Tr) → Bool, Builds Src {g} ((planBudget 0 + J).eval k) →
      trimGap k p j g (coarseUnit k) (rootRadius k) ≤ stepTolerance k / (2:ℝ)^m) :
    genuineYes k f (coarseUnit k) (rootRadius k) ≤
      genuineYes k (f ∘ slide k (Pi.single j 1)) (coarseUnit k) (rootRadius k) +
        stepTolerance k := by
  rw [add_comm,← sub_le_iff_le_add,trim_identity k p]
  have hr : D = 2^(upperLength k) := by
    unfold Disclosure.Selective.Counts.radixSize
    rw [Disclosure.Selective.Counts.high_width k hk]
    rfl
  have hh (Y : ShortRows k D) :
      Builds Src {f ∘ changeUpper k (fun _ ↦ Y)} ((planBudget 0+J).eval k) := by
    rw [Polynomial.eval_add]
    simpa only [pull,Set.image_singleton] using!
      (plan_gates k _ hr (u := carryMod k) (fun _ ↦ Y) 0
        (by rw [Polynomial.eval_zero]; exact flat_plan k _ _ _)).series
          (hf.subst (changeUpper k (fun _ ↦ Y)))
  refine le_trans (Finset.sum_le_sum (fun v _ ↦ Finset.expect_le Finset.univ_nonempty
    (fun R _ ↦ h _ (hh (guessedTable k p v R))))) ?_
  simp
  field_simp
  exact le_rfl

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
