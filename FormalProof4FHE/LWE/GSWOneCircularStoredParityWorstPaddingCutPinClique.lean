import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutPinExterior

/-! # Full access outside a clique of the assumed LWE dimension -/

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

theorem clique_reader_pseudorandom {dim : ℕ → ℕ} (hl : Hard dim) (M J L : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ {m : ℕ} (p : Fin m → Fin (dimension i))
        (f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
        (∃ U : Finset (Fin (dimension i)), U.card = dim i ∧ ∀ a, p a ∉ U) →
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (L.eval i) →
        StarReader i p M J f →
        |1 - genuineReject i f (coarseUnit i) (rootRadius i) - density f| ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := exterior_spokes hl L
  obtain ⟨δ,hδ,h'⟩ := exterior_spokes hl (starCost M J)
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


def CliqueReader (U : Finset (Fin N)) (M J : Polynomial ℕ) (f : (Tr) → Bool) :=
  ∃ g : Fin (M.eval k) → (Tr) → Bool, (∀ i, ThresholdFamily k M J (g i)) ∧
    ∀ X Y, publicPart k X = publicPart k Y →
      (∀ j : Edge k, (j.val.1 ∉ U ∨ j.val.2 ∉ U) → (X.2 j).2 = (Y.2 j).2) →
      (∀ i, g i X = g i Y) → f X = f Y

noncomputable def outerPins (U : Finset (Fin N)) (a : Fin (Fintype.card {i : Fin N // i ∉ U})) :=
  ((Fintype.equivFin {i : Fin N // i ∉ U}).symm a).val

theorem clique_to_star (U : Finset (Fin N)) (M J : Polynomial ℕ) (f : (Tr) → Bool)
    (h : CliqueReader k U M J f) : StarReader k (outerPins k U) M J f := by
  obtain ⟨g,hg,hf⟩ := h
  refine ⟨g,hg,?_⟩
  intro X Y hx hb ht
  refine hf X Y hx (fun j hj ↦ hb j ?_) ht
  have he (x : Fin N) (h : x ∉ U) : ∃ a, outerPins k U a = x :=
    ⟨Fintype.equivFin {i : Fin N // i ∉ U} ⟨x,h⟩,by simp [outerPins]⟩
  exact hj.imp (he _) (he _)

theorem clique_pseudorandom {dim : ℕ → ℕ} (hl : Hard dim) (M J L : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (U : Finset (Fin (dimension i)))
        (f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
        U.card = dim i →
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (L.eval i) →
        CliqueReader i U M J f →
        |1 - genuineReject i f (coarseUnit i) (rootRadius i) - density f| ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := clique_reader_pseudorandom hl M J L
  refine ⟨ε,hε,h.mono ?_⟩
  intro i hi' U f hu hf hc
  exact hi' (outerPins i U) f
    ⟨U,hu,fun a ↦ ((Fintype.equivFin {x : Fin (dimension i) // x ∉ U}).symm a).property⟩
    hf (clique_to_star i U M J f hc)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
