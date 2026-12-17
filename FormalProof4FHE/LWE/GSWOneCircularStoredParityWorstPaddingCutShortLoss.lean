import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutShortFamily

/-! # Average recovery with independent uniform integer errors -/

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

def integerBox (b : ℕ) (x : Edge k → Fin (2*b+1)) : Edge k → ℤ :=
  fun j ↦ ((x j).val : ℤ) - b

noncomputable def quotientLoss (g : ShortRows k q → Secret k) (u b : ℕ) :=
  𝔼 A : ShortMasks k q, 𝔼 s : Secret k, 𝔼 x : Edge k → Fin (2*b+1),
    flag (g (shortRows k A s (integerBox k b x) u) ≠ s)

theorem quotient_loss_le (g : ShortRows k q → Secret k) (u b : ℕ) :
    quotientLoss k g u b ≤ quotientRisk k g u b := by
  apply Finset.expect_le_expect
  intro A _
  apply Finset.expect_le
  · exact Finset.univ_nonempty
  intro s _
  apply Finset.expect_le
  · exact Finset.univ_nonempty
  intro x _
  by_cases h : shortGood k g u b A
  · have he (j : Edge k) : (integerBox k b x j).natAbs ≤ b := by
      unfold integerBox
      have := (x j).isLt
      omega
    simp [h,flag,h s _ he]
  simp only [flag,ite_eq_right h]
  split <;> norm_num

theorem circular_of_quotient_loss (hl : Hard dimension)
    (h : ∀ J : Polynomial ℕ, ∃ R : Polynomial ℕ, ∀ᶠ i in atTop,
      ∀ g : ShortRows i (quotientMod i) → Secret i,
        (∀ o, Builds (quotientWires i (quotientMod i) (quotientWidth i))
          {fun X ↦ g X o} (J.eval i)) →
        1 ≤ ((R.eval i : ℕ):ℝ) * quotientLoss i g (rootCoefficient i) (rootRadius i)) :
    Circular := by
  by_contra hn
  obtain ⟨J,ε,hε,hs⟩ := quotient_of_failure hl hn
  obtain ⟨R,hR⟩ := h J
  obtain ⟨i,⟨g,hg,hr⟩,ht,he⟩ := (hs.and_eventually
    (hR.and (eventually_small (scaled R hε)))).exists
  exact he.not_ge ((ht g hg).trans (mul_le_mul_of_nonneg_left
    ((quotient_loss_le i g _ _).trans hr) (Nat.cast_nonneg _)))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
