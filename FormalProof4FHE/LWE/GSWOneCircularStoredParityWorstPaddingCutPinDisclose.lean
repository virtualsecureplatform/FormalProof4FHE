import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutPinReader

/-! # The uniform decision comparison with exterior secret coordinates available -/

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

noncomputable def disclosedAccept (U : Finset (Fin N)) (F : JointTest k) (r : ℕ) :=
  𝔼 s : Secret k, 𝔼 A, 𝔼 x, flag
    (F (maskOff k U s) (basicRows k A s (fun j ↦ (integerBox k r x j : T))) = true)

theorem disclosed_bound (U : Finset (Fin N)) (F : JointTest k) (ε y : ℝ)
    (h : Disclosure.Selective.Counts.share E₀ (rootRadius k) (narrowPrecision k) *
      disclosedAccept k U F (rootRadius k) ≤ y + ε) :
    disclosedAccept k U F (rootRadius k) ≤ y + (ε + boxSlack k) := by
  have ha : disclosedAccept k U F (rootRadius k) ≤ 1 := by
    apply Finset.expect_le Finset.univ_nonempty
    intro s _
    apply Finset.expect_le Finset.univ_nonempty
    intro A _
    apply Finset.expect_le Finset.univ_nonempty
    intro x _
    unfold flag
    split <;> norm_num
  have hn : 0 ≤ disclosedAccept k U F (rootRadius k) := by
    apply Finset.expect_nonneg
    intro s _
    apply Finset.expect_nonneg
    intro A _
    apply Finset.expect_nonneg
    intro x _
    unfold flag
    split <;> norm_num
  have ht := (mul_le_mul_of_nonneg_right
    (share_lower E₀ (rootRadius k) (narrowPrecision k)) hn).trans
    (mul_le_mul_of_nonneg_left ha (by positivity))
  unfold boxSlack
  linarith only [h,ht]

theorem disclosed_ordinary (hk : 3 ≤ k) (r : Slots k) (U : Finset (Fin N))
    (F : JointTest k) (x : NoiseT) :
    rowMean k hk r (fun s e A ↦ flag (F (maskOff k U s) (basicRows k A s (e+x)) = true)) =
    jointRead k hk r U Finset.univ (fun t ↦ F t ∘ addRows k (fun j ↦ (0,x j)))
      (fun s _ ↦ s) := by
  have he (t : Secret k) (A : Coefficients k) (s : Secret k) (e : NoiseT) :
      outputValue k (F t ∘ addRows k (fun j ↦ (0,x j)))
        (omitInternal k Finset.univ A s e) =
      flag (F t (basicRows k A s (e+x)) = true) := by
    have ht : addRows k (fun j ↦ (0,x j)) (omitInternal k Finset.univ A s e) =
        basicRows k A s (e+x) := by
      funext j
      simp [addRows,omitInternal,labelledRows,basicRows,add_assoc]
    unfold outputValue
    rw [Function.comp_apply,ht]
    cases F t (basicRows k A s (e+x)) <;> simp [flag]
  simp only [jointRead,he]

theorem disclosed_upper {dim : ℕ → ℕ} (hl : Hard dim) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (U : Finset (Fin (dimension i))) (F : JointTest i) (y : ℝ),
        U.card = dim i → (∀ t, Builds (systemWires i) {F t} (J.eval i)) →
        (∀ t, density (F t) = y) →
        disclosedAccept i U F (rootRadius i) ≤ y + ε i := by
  obtain ⟨ε,hε,h⟩ := joint_secret_hard hl (injectCost+J)
  refine ⟨_,negligible_ofReal_add hε box_slack_small,?_⟩
  filter_upwards [eventually_ge_atTop 3] with i hk
  intro U F y hu hf hy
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
  simp only [jointIndependent,density_add_rows,hy,Finset.expect_const Finset.univ_nonempty] at ht
  exact sub_le_iff_le_add'.mp (abs_le.mp ht).2

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
