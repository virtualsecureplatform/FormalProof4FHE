import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutShortWires

/-! # A sufficient LWE recovery bound with masked quadratic hints -/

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

noncomputable def carryLoss (g : ShortRows k u × ShortRows k D → Secret k) (b : ℕ) :=
  𝔼 A : ShortMasks k u × ShortMasks k D, 𝔼 s : Secret k, 𝔼 x : Edge k → Fin (2*b+1),
    flag (g (carryView k A s (integerBox k b x)) ≠ s)

theorem carry_loss_eq (hq : q = u*D) (g : ShortRows k q → Secret k) (b : ℕ) :
    carryLoss k (u := u) (g ∘ joinView k q) b = quotientLoss k g u b := by
  unfold carryLoss quotientLoss
  apply Fintype.expect_equiv (Equiv.ofBijective _ (join_bijective k hq))
  intro A
  simp only [Function.comp_apply,carry_exact k hq,Equiv.ofBijective_apply]

abbrev lowLength (i : ℕ) := i+2+2*Nat.sqrt i
abbrev upperLength (i : ℕ) := 2*(i+1)
abbrev carryMod (i : ℕ) : ℕ := 2^(lowLength i)

theorem circular_of_carry_loss (hl : Hard dimension)
    (h : ∀ J : Polynomial ℕ, ∃ R : Polynomial ℕ, ∀ᶠ i in atTop,
      ∀ g : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Secret i,
        (∀ o, Builds (carryWires i (carryMod i) (lowLength i) (upperLength i))
          {fun X ↦ g X o} (J.eval i)) →
        1 ≤ ((R.eval i : ℕ):ℝ) * carryLoss i g (rootRadius i)) :
    Circular := by
  apply circular_of_quotient_loss hl
  intro J
  obtain ⟨R,hR⟩ := h J
  refine ⟨R,?_⟩
  filter_upwards [hR,eventually_ge_atTop 1] with i hi' hi
  intro g hg
  have hr : radixSize i = 2^(upperLength i) := by
    unfold Disclosure.Selective.Counts.radixSize
    rw [Disclosure.Selective.Counts.high_width i hi]
    rfl
  have hw : quotientWidth i = lowLength i + upperLength i := by
    unfold quotientWidth lowLength upperLength
    omega
  have hq : quotientMod i = carryMod i * radixSize i := by
    unfold quotientMod carryMod
    rw [hw,pow_add,hr]
  have he := join_view_gates i (lowLength i) (upperLength i) rfl hr hq
  have hb := hi' (g ∘ joinView i (quotientMod i)) (fun o ↦ by
    have ht := hg o
    rw [hw] at ht
    simpa only [pull,Set.image_singleton,zero_add] using!
      he.series (ht.subst (joinView i (u := carryMod i) (quotientMod i))))
  rw [carry_loss_eq i hq] at hb
  exact hb

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
