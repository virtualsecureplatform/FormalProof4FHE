import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutPinSpokes

/-! # Comparing with a transcript retaining complete rows on chosen stars -/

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

noncomputable def spokeAccept (p : Fin m → Fin N) (f : (PairRows) → Bool) (d b : ℕ) :=
  𝔼 A : PairMasks, 𝔼 s : Secret k, 𝔼 x : Edge k → Fin (2*b+1),
    flag (f (spokeBase k p s (coarseView k d A s (integerBox k b x))) = true)

theorem spokes_pseudorandom (hl : Hard dimension) (Q J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ {m : ℕ} (p : Fin m → Fin (dimension i))
        (f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
        2^m ≤ Q.eval i →
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) →
        |spokeAccept i p f (coarseUnit i) (rootRadius i) - density f| ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := partition_pseudorandom hl Q 0 J
  refine ⟨ε,hε,h.mono ?_⟩
  intro i hi' m p f hm hf
  exact hi' (fixedPins i p) (fun v _ ↦ spokeRow i p v) f (by simpa using hm)
    (by rw [Polynomial.eval_zero]; exact fun _ ↦ flat_plan i _ _ _) hf

def CoversOthers (p : Fin m → Fin N) (f a : (PairRows) → Bool) :=
  ∀ X z, (∀ j, touchesPins k p j → z j = false) →
    f (bumpBody k X z) ≠ f X → a X = true

private theorem pin_mean_abs {α : Type} [Fintype α] (F G : α → ℝ)
    (h : ∀ x, |F x| ≤ G x) : |𝔼 x, F x| ≤ 𝔼 x, G x := by
  apply abs_le.mpr
  constructor
  · rw [← Finset.expect_neg_distrib]
    exact Finset.expect_le_expect fun x _ ↦ (abs_le.mp (h x)).1
  exact Finset.expect_le_expect fun x _ ↦ (abs_le.mp (h x)).2

theorem spoke_gap (p : Fin m → Fin N) (f a : (PairRows) → Bool) (d b : ℕ) (h : CoversOthers k p f a) :
    |1 - genuineReject k f d b - spokeAccept k p f d b| ≤ spokeAccept k p a d b := by
  have hpt (s : Secret k) (X : PairRows) :
      |1 - flag (f X = false) - flag (f (spokeBase k p s X) = true)| ≤
        flag (a (spokeBase k p s X) = true) := by
    by_cases he : f X = f (spokeBase k p s X)
    · rw [he]
      cases f (spokeBase k p s X) <;> simp [flag] <;> split <;> norm_num
    have ha := h (spokeBase k p s X) (othersPattern k p s)
      (fun j hj ↦ by simp [othersPattern,hj]) (by rw [spoke_restore]; exact he)
    rw [ha]
    unfold flag
    simp only [ite_true]
    split <;> split <;> norm_num
  unfold genuineReject spokeAccept
  rw [← Finset.expect_const (Finset.univ_nonempty (α := PairMasks)) (1:ℝ),
    ← Finset.expect_sub_distrib,← Finset.expect_sub_distrib]
  apply pin_mean_abs
  intro A
  rw [← Finset.expect_const (Finset.univ_nonempty (α := Secret k)) (1:ℝ),
    ← Finset.expect_sub_distrib,← Finset.expect_sub_distrib]
  apply pin_mean_abs
  intro s
  rw [← Finset.expect_const (Finset.univ_nonempty (α := Edge k → Fin (2*b+1))) (1:ℝ),
    ← Finset.expect_sub_distrib,← Finset.expect_sub_distrib]
  exact pin_mean_abs _ _ (fun x ↦ hpt s _)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
