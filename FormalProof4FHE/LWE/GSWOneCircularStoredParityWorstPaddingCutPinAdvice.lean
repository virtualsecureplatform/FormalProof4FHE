import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutPinSplit

/-! # Programming affine corrections with an arbitrary number of known coordinates -/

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

local notation "Pad" => Edge k → Fin N → Z
local notation "Pins" => Fin N → Bool

theorem disclosed_bare_gap {dim : ℕ → ℕ} (hl : Hard dim) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (U : Finset (Fin (dimension i)))
        (G : Secret i → ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool) (y : ℝ),
        U.card = dim i →
        (∀ t, Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {G t} (J.eval i)) →
        (∀ t, density (G t) = y) → |disclosedBare i U G (rootRadius i) - y| ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := disclosed_gap hl J
  refine ⟨ε,hε,?_⟩
  filter_upwards [h,eventually_ge_atTop 4] with i hi' hk
  intro U G y hu hg hy
  have hd : quotientMod i ∣ radixSize i * radixSize i :=
    ⟨rootFactor i,(quotient_factor i hk).symm.trans (Nat.mul_comm _ _)⟩
  have hr : radixSize i = 2^(upperLength i) := by
    unfold Disclosure.Selective.Counts.radixSize
    rw [Disclosure.Selective.Counts.high_width i (by omega)]
    rfl
  have hw : quotientWidth i = lowLength i + upperLength i := by
    unfold quotientWidth lowLength upperLength
    omega
  have hq : quotientMod i = carryMod i * radixSize i := by
    unfold quotientMod carryMod
    rw [hw,pow_add,hr]
  have ht : lowLength i + upperLength i ≤ (width i-cutoff i)+(width i-cutoff i) := by
    have hn := Nat.le_of_dvd (Nat.mul_pos (NeZero.pos _) (NeZero.pos _) : 0 < radixSize i * radixSize i) hd
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [← hw,pow_add (2:ℕ) (width i-cutoff i)]
    exact hn
  rw [disclosed_split i hd hq]
  apply hi' U _ y hu
  · intro t
    have he := bare_gates i (lowLength i) (upperLength i) hd rfl hr hq ht
    simpa only [pull,Set.image_singleton,zero_add,Function.comp_def] using!
      he.series ((hg t).subst (divideRows i (carryMod i) ∘ reduceRows i hd))
  intro t
  exact (split_density i hd hq (G t)).trans (hy t)

noncomputable def disclosedPlan (U : Finset (Fin N)) (P : Secret k → LowPlan k u)
    (f : (PairRows) → Bool) (b : ℕ) :=
  𝔼 A : PairMasks, 𝔼 s : Secret k, 𝔼 x : Edge k → Fin (2*b+1),
    flag (f (respond k (P (maskOff k U s)) s (bareView k A s (integerBox k b x))) = true)

theorem disclosed_plan_eq (U : Finset (Fin N)) (P : Secret k → LowPlan k u)
    (f : (PairRows) → Bool) (b : ℕ) :
    disclosedPlan k U P f b = disclosedBare k U (fun t ↦ f ∘ changeUpper k (P t)) b := by
  unfold disclosedPlan disclosedBare
  conv_lhs => rw [Finset.expect_comm]
  conv_rhs => rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro s _
  conv_lhs => rw [Finset.expect_comm]
  conv_rhs => rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro x _
  symm
  apply Fintype.expect_equiv (planShift k (P (maskOff k U s)) s (integerBox k b x))
  intro A
  simp only [plan_simulate,Function.comp_apply]

theorem disclosed_plan_gap {dim : ℕ → ℕ} (hl : Hard dim) (K J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (U : Finset (Fin (dimension i)))
        (P : Secret i → LowPlan i (carryMod i))
        (f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
        U.card = dim i →
        (∀ t, PlanSize i (lowLength i) (upperLength i) (K.eval i) (P t)) →
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) →
        |disclosedPlan i U P f (rootRadius i) - density f| ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := disclosed_bare_gap hl (planBudget K+J)
  refine ⟨ε,hε,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with i hi' hk
  intro U P f hu hp hf
  rw [disclosed_plan_eq]
  refine hi' _ _ _ hu ?_ (fun t ↦ plan_density i (P t) f)
  intro t
  have hr : radixSize i = 2^(upperLength i) := by
    unfold Disclosure.Selective.Counts.radixSize
    rw [Disclosure.Selective.Counts.high_width i hk]
    rfl
  rw [Polynomial.eval_add]
  simpa only [pull,Set.image_singleton] using!
    (plan_gates i _ hr (P t) K (hp t)).series (hf.subst (changeUpper i (P t)))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
