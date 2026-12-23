import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutStrideReduction

/-! # Binary LWE with arbitrary tests selected by the exterior secret -/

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


noncomputable def outerDensity {α : Type} [Fintype α] (U : Finset (Fin N))
    (F : Secret k → α → Bool) := 𝔼 s : Secret k, density (F (maskOff k U s))

theorem outer_upper {dim : ℕ → ℕ} (hl : Hard dim) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (U : Finset (Fin (dimension i))) (F : JointTest i),
        U.card = dim i → (∀ t, Builds (systemWires i) {F t} (J.eval i)) →
        disclosedAccept i U F (rootRadius i) ≤ outerDensity i U F + ε i := by
  obtain ⟨ε,hε,h⟩ := joint_secret_hard hl (injectCost+J)
  refine ⟨_,negligible_ofReal_add hε box_slack_small,?_⟩
  filter_upwards [eventually_ge_atTop 3] with i hk
  intro U F hu hf
  obtain ⟨a⟩ := slots_exist i
  apply disclosed_bound i U F (ε i)
  refine (basic_event_transfer i hk a (rootRadius i) (fun s X ↦ F (maskOff i U s) X = true)).trans ?_
  refine le_trans ?_ (expectation_const (boxLaw i (rootRadius i+(narrowPrecision i+0))) _).le
  apply Span.mono_E
  intro x
  rw [disclosed_ordinary]
  let Y : System i := fun j ↦ (0,unpackBox i x j)
  have ht := h i hk a U Finset.univ (fun t ↦ F t ∘ addRows i Y) hu
    (Finset.subset_univ _) (by
      intro t
      rw [Polynomial.eval_add]
      simpa only [pull,Set.image_singleton] using!
        (add_rows_gates i (by omega) Y).series ((hf t).subst (addRows i Y)))
  simp only [jointIndependent,density_add_rows] at ht
  exact sub_le_iff_le_add'.mp (abs_le.mp ht).2

def OuterBound (dim : ℕ → ℕ) : Prop := ∀ J : Polynomial ℕ,
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (U : Finset (Fin (dimension i))) (F : JointTest i),
        U.card = dim i → (∀ t, Builds (systemWires i) {F t} (J.eval i)) →
        disclosedAccept i U F (rootRadius i) ≤ outerDensity i U F + ε i

theorem outer_bound {dim : ℕ → ℕ} (hl : Hard dim) : OuterBound dim := outer_upper hl

theorem outer_bare_upper_of_bound {dim : ℕ → ℕ} (hl : OuterBound dim) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (U : Finset (Fin (dimension i)))
        (G : Secret i → ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
        U.card = dim i →
        (∀ t, Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {G t} (J.eval i)) →
        disclosedBare i U G (rootRadius i) ≤ outerDensity i U G + ε i := by
  obtain ⟨ε,hε,h⟩ := hl J
  refine ⟨ε,hε,?_⟩
  filter_upwards [h,eventually_ge_atTop 4] with i hi' hk
  intro U G hu hg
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
  refine (hi' U _ hu ?_).trans ?_
  · intro t
    have he := bare_gates i (lowLength i) (upperLength i) hd rfl hr hq ht
    simpa only [pull,Set.image_singleton,zero_add,Function.comp_def] using!
      he.series ((hg t).subst (divideRows i (carryMod i) ∘ reduceRows i hd))
  exact add_le_add (Finset.expect_le_expect fun s _ ↦
    (split_density i hd hq (G (maskOff i U s))).le) le_rfl


theorem outer_bare_upper {dim : ℕ → ℕ} (hl : Hard dim) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (U : Finset (Fin (dimension i)))
        (G : Secret i → ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
        U.card = dim i →
        (∀ t, Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {G t} (J.eval i)) →
        disclosedBare i U G (rootRadius i) ≤ outerDensity i U G + ε i :=
  outer_bare_upper_of_bound (outer_bound hl) J

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
