import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutPinAdvice

/-! # Uniform comparison for all products outside a chosen subset -/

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

private theorem pin_avg_gap {α : Type} [Fintype α] (F G : α → ℝ)
    (h : ∀ x, |F x| ≤ G x) : |𝔼 x, F x| ≤ 𝔼 x, G x := by
  apply abs_le.mpr
  constructor
  · rw [← Finset.expect_neg_distrib]
    exact Finset.expect_le_expect fun x _ ↦ (abs_le.mp (h x)).1
  exact Finset.expect_le_expect fun x _ ↦ (abs_le.mp (h x)).2


theorem pin_truncation (p : Fin m → Fin N) (U : Finset (Fin N))
    (hp : ∀ a, p a ∉ U) (g : (PairRows) → Bool) (d b : ℕ) (hd : 0 < d) :
    |spokeAccept k p g d b - disclosedPlan k U
      (fun t _ ↦ spokeRow k p (readPins k p t)) g b| ≤ coarsePenalty k u (N*d+b) := by
  have heq (s : Secret k) : readPins k p (maskOff k U s) = readPins k p s := by
    funext a
    simp [readPins,maskOff,hp]
  let r := N*d+b
  have hc : (𝔼 A : PairMasks, 𝔼 s : Secret k, flag (carryBorder k r A s)) ≤
      coarsePenalty k u r := by
    rw [Finset.expect_comm]
    refine le_trans (Finset.expect_le_expect (fun s _ ↦ carry_border_rate k (u := u) s r)) ?_
    rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,
      Fintype.expect_eq_sum_div_card]
    have hz : (∑ s : Secret k, flag (s = fun _ ↦ false)) = 1 := by
      rw [Finset.sum_eq_single (fun _ ↦ false)]
      · simp [flag]
      · intro s _ hs
        simp [flag,hs]
      simp
    rw [hz]
    simp [Secret,coarsePenalty]
  refine le_trans ?_ hc
  unfold spokeAccept disclosedPlan
  rw [← Finset.expect_sub_distrib]
  apply pin_avg_gap
  intro A
  rw [← Finset.expect_sub_distrib]
  apply pin_avg_gap
  intro s
  rw [← Finset.expect_const (Finset.univ_nonempty (α := Edge k → Fin (2*b+1)))
    (flag (carryBorder k r A s)),← Finset.expect_sub_distrib]
  apply pin_avg_gap
  intro x
  by_cases h : carryBorder k r A s
  · simp only [flag,ite_eq_left h]
    split <;> split <;> norm_num
  have he (j : Edge k) : (integerBox k b x j).natAbs ≤ b := by
    unfold integerBox
    have := (x j).isLt
    omega
  unfold spokeBase
  rw [coarse_exact k d b hd A s _ he h,delete_exact]
  simp only [heq,sub_self,abs_zero]
  simp [flag,h]

theorem exterior_spokes {dim : ℕ → ℕ} (hl : Hard dim) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ {m : ℕ} (p : Fin m → Fin (dimension i))
        (f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
        (∃ U : Finset (Fin (dimension i)), U.card = dim i ∧ ∀ a, p a ∉ U) →
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) →
        |spokeAccept i p f (coarseUnit i) (rootRadius i) - density f| ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := disclosed_plan_gap hl 0 J
  refine ⟨_,negligible_ofReal_add truncation_negligible hε,h.mono ?_⟩
  rintro i hi' m p f ⟨U,hu,hp⟩ hf
  have ht := hi' U (fun t _ ↦ spokeRow i p (readPins i p t)) f hu
    (by rw [Polynomial.eval_zero]; exact fun _ ↦ flat_plan i _ _ _) hf
  exact (abs_sub_le _ _ _).trans (add_le_add
    (pin_truncation i p U hp f _ _ (by unfold coarseUnit; positivity)) ht)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
