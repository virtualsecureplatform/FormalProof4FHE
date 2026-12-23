import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutPinGap

/-! # Full star bodies and simultaneous threshold tests on all high bodies -/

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

def StarReader (p : Fin m → Fin N) (M J : Polynomial ℕ) (f : (Tr) → Bool) :=
  ∃ g : Fin (M.eval k) → (Tr) → Bool,
    (∀ i, ThresholdFamily k M J (g i)) ∧
    ∀ X Y, publicPart k X = publicPart k Y →
      (∀ j, touchesPins k p j → (X.2 j).2 = (Y.2 j).2) →
      (∀ i, g i X = g i Y) → f X = f Y

noncomputable def starCost (M J : Polynomial ℕ) :=
  anyBudget M (anyBudget M (alertBudget (cornerBudget (J+1)+J)))

theorem star_cover (hk : 1 ≤ k) (p : Fin m → Fin N) (M J : Polynomial ℕ)
    (f : (Tr) → Bool) (h : StarReader k p M J f) :
    ∃ a : (Tr) → Bool, Builds Src {a} ((starCost M J).eval k) ∧
      CoversOthers k p f a ∧ density a ≤ ((M.eval k : ℕ):ℝ) *
        (((M.eval k : ℕ):ℝ) * (2*edgeFraction k)) := by
  obtain ⟨g,hg,hf⟩ := h
  choose a ha hc hd using fun i ↦ family_alarm k hk M _ (g i)
    (threshold_family k hk M J (g i) (hg i))
  refine ⟨anyAlert k a,any_gates k M _ a ha,?_,any_density k a _ hd⟩
  intro X z hz he
  apply decide_eq_true
  by_contra hn
  apply he
  apply hf (bumpBody k X z) X rfl
  · intro j hj
    simp [bumpBody,upperTranslate,hz j hj]
  intro i
  by_contra ht
  exact hn ⟨i,hc i X z ht⟩

theorem star_reader_pseudorandom (hl : Hard dimension) (Q M J L : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ {m : ℕ} (p : Fin m → Fin (dimension i))
        (f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
        2^m ≤ Q.eval i →
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (L.eval i) →
        StarReader i p M J f →
        |1 - genuineReject i f (coarseUnit i) (rootRadius i) - density f| ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := spokes_pseudorandom hl Q L
  obtain ⟨δ,hδ,h'⟩ := spokes_pseudorandom hl Q (starCost M J)
  refine ⟨_,negligible_ofReal_add (negligible_ofReal_add
    (scaled M (scaled M (scaled 2 edge_fraction_small))) hδ) hε,?_⟩
  filter_upwards [h,h',eventually_ge_atTop 1] with i hi' ht hk
  intro m p f hm hf hc
  obtain ⟨a,ha,hb,hd⟩ := star_cover i hk p M J f hc
  have hu := (abs_le.mp (ht p a hm ha)).2
  refine (abs_sub_le _ (spokeAccept i p f (coarseUnit i) (rootRadius i)) _).trans
    (add_le_add ((spoke_gap i p f a _ _ hb).trans ?_) (hi' p f hm hf))
  rw [Polynomial.eval_ofNat,Nat.cast_ofNat]
  linarith only [hu,hd]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
