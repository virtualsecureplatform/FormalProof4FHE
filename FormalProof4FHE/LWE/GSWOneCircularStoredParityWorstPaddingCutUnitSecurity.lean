import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutUnitOrient

/-! # Genuine quadratic hints against polynomial families of high-body thresholds -/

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

def ThresholdFamily (M J : Polynomial ℕ) (f : (Tr) → Bool) :=
  ∃ (w : Fin (M.eval k) → PublicPart k (carryMod k) → Edge k → ℝ)
    (c : Fin (M.eval k) → PublicPart k (carryMod k) → ℝ),
    (∀ i j, Builds Src {fun X ↦ slopeSigns k (w i) (publicPart k X) j} (J.eval k)) ∧
    (∀ i, Builds Src {highThreshold k (w i) (c i)} (J.eval k)) ∧
    ∀ X Y, publicPart k X = publicPart k Y →
      (∀ i, highThreshold k (w i) (c i) X = highThreshold k (w i) (c i) Y) → f X = f Y

theorem threshold_family (hk : 1 ≤ k) (M J : Polynomial ℕ) (f : (Tr) → Bool)
    (h : ThresholdFamily k M J f) :
    CornerFamily k M (cornerBudget (J+1)+J) f := by
  obtain ⟨w,c,hs,hg,hf⟩ := h
  refine ⟨fun i ↦ highThreshold k (w i) (c i),fun i ↦ slopeSigns k (w i),
    fun i ↦ linear_corners k _ _,?_,?_,hf⟩
  · intro i
    have ht := corner_gates k hk (J+1) (slopeSigns k (w i)) (fun j ↦
      (hs i j).budget (by rw [Polynomial.eval_add]; exact Nat.le_add_right _ _))
    rw [Polynomial.eval_add]
    simpa only [pull,Set.image_singleton] using!
      ht.series ((hg i).subst (corner k (slopeSigns k (w i))))
  intro i
  have ht := corner_gates k hk (J+1) (opposite k (slopeSigns k (w i))) (by
    intro j
    rw [Polynomial.eval_add,Polynomial.eval_one]
    exact combine (hs i j) (Builds.constant _ false) (fun x _ ↦ !x))
  rw [Polynomial.eval_add]
  simpa only [pull,Set.image_singleton] using!
    ht.series ((hg i).subst (corner k (opposite k (slopeSigns k (w i)))))

theorem corners_pseudorandom (hl : Hard dimension) (M J L : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool,
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (L.eval i) →
        CornerFamily i M J f →
        |1 - genuineReject i f (coarseUnit i) (rootRadius i) - density f| ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := deleted_pseudorandom hl L
  obtain ⟨δ,hδ,h'⟩ := deleted_pseudorandom hl (anyBudget M (alertBudget J))
  refine ⟨_,negligible_ofReal_add (negligible_ofReal_add
    (scaled M (scaled 2 edge_fraction_small)) hδ) hε,?_⟩
  filter_upwards [h,h',eventually_ge_atTop 1] with i hi' ht hk
  intro f hf hc
  obtain ⟨a,ha,hb,hd⟩ := family_alarm i hk M J f hc
  have hu := (abs_le.mp (ht a ha)).2
  refine (abs_sub_le _ (deletedAccept i f (coarseUnit i) (rootRadius i)) _).trans
    (add_le_add ((covered_gap i f a _ _ hb).trans ?_) (hi' f hf))
  rw [Polynomial.eval_ofNat,Nat.cast_ofNat]
  linarith only [hu,hd]

theorem thresholds_pseudorandom (hl : Hard dimension) (M J L : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool,
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (L.eval i) →
        ThresholdFamily i M J f →
        |1 - genuineReject i f (coarseUnit i) (rootRadius i) - density f| ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := corners_pseudorandom hl M (cornerBudget (J+1)+J) L
  refine ⟨ε,hε,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with i hi' hk
  exact fun f hf hc ↦ hi' f hf (threshold_family i hk M J f hc)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
