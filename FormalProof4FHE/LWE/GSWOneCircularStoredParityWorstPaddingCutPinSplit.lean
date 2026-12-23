import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutPinDisclose

/-! # Uniform comparison after digit splitting with exterior advice -/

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

theorem disclosed_not (U : Finset (Fin N)) (F : JointTest k) (b : ℕ) :
    disclosedAccept k U (fun t x ↦ !(F t x)) b + disclosedAccept k U F b = 1 := by
  unfold disclosedAccept
  rw [← Finset.expect_add_distrib]
  refine Eq.trans ?_ (Finset.expect_const (Finset.univ_nonempty (α := Secret k)) (1:ℝ))
  apply Finset.expect_congr rfl
  intro s _
  rw [← Finset.expect_add_distrib]
  refine Eq.trans ?_ (Finset.expect_const (Finset.univ_nonempty (α := Coefficients k)) (1:ℝ))
  apply Finset.expect_congr rfl
  intro A _
  exact density_not (fun x ↦ F (maskOff k U s)
    (basicRows k A s (fun j ↦ (integerBox k b x j : T))))


theorem disclosed_gap {dim : ℕ → ℕ} (hl : Hard dim) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (U : Finset (Fin (dimension i))) (F : JointTest i) (y : ℝ),
        U.card = dim i → (∀ t, Builds (systemWires i) {F t} (J.eval i)) →
        (∀ t, density (F t) = y) →
        |disclosedAccept i U F (rootRadius i) - y| ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := disclosed_upper hl (J+1)
  refine ⟨ε,hε,h.mono ?_⟩
  intro i hi' U F y hu hf hy
  have hp := hi' U F y hu (fun t ↦ (hf t).budget
    (by rw [Polynomial.eval_add]; exact Nat.le_add_right _ _)) hy
  have hn := hi' U (fun t x ↦ !(F t x)) (1-y) hu (by
    intro t
    rw [Polynomial.eval_add,Polynomial.eval_one]
    exact combine (hf t) (Builds.constant _ false) (fun x _ ↦ !x)) (by
      intro t
      rw [← hy t]
      exact eq_sub_of_add_eq (density_not (F t)))
  exact abs_le.mpr ⟨by linarith only [hn,disclosed_not i U F (rootRadius i)],
    by linarith only [hp]⟩

noncomputable def disclosedBare (U : Finset (Fin N)) (F : Secret k → (PairRows) → Bool)
    (b : ℕ) :=
  𝔼 A : PairMasks, 𝔼 s : Secret k, 𝔼 x : Edge k → Fin (2*b+1),
    flag (F (maskOff k U s) (bareView k A s (integerBox k b x)) = true)

theorem disclosed_split (h : q ∣ D*D) (hq : q = u*D) (U : Finset (Fin N))
    (G : Secret k → (PairRows) → Bool) (b : ℕ) :
    disclosedBare k U G b =
      disclosedAccept k U (fun t ↦ G t ∘ divideRows k u ∘ reduceRows k h) b := by
  unfold disclosedBare disclosedAccept
  rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro s _
  let F := fun A : ShortMasks k q ↦ 𝔼 x, flag
    (G (maskOff k U s) (divideRows k u (shortRows k A s (integerBox k b x) 0)) = true)
  refine Eq.trans (b := 𝔼 A, F A) ?_ ?_
  · apply Fintype.expect_equiv (Equiv.ofBijective _ (join_bijective k hq))
    intro A
    simp only [F,Equiv.ofBijective_apply,← bare_join k hq,divide_join k hq]
  rw [← project_average k h F]
  simp only [F,Function.comp_apply,reduce_basic]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
