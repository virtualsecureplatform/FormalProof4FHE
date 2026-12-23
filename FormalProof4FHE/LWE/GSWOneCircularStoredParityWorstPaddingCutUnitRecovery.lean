import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutUnitSecurity

/-! # Negligible whole-secret recovery for threshold decoders -/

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

theorem validation_family (M J : Polynomial ℕ) (g : (Tr) → Secret k) (b : ℕ)
    (h : ∀ o, ThresholdFamily k M J (fun X ↦ g X o)) :
    ThresholdFamily k (size*M) J (validateLow k b g) := by
  unfold ThresholdFamily at h
  choose w c hs hg hf using h
  let p : Fin ((size*M).eval k) ≃ Fin N × Fin (M.eval k) :=
    Fintype.equivOfCardEq (by
      simp only [Fintype.card_prod,Fintype.card_fin,Polynomial.eval_mul,size_eq])
  refine ⟨fun i ↦ w (p i).1 (p i).2,fun i ↦ c (p i).1 (p i).2,
    fun i ↦ hs _ _,fun i ↦ hg _ _,?_⟩
  intro X Y he ht
  have hx : X.1 = Y.1 := by
    have ha := congrArg Prod.fst he
    exact ha
  have hy : g X = g Y := by
    funext o
    apply hf o X Y he
    intro a
    simpa only [Equiv.apply_symm_apply] using ht (p.symm (o,a))
  unfold validateLow
  rw [hx,hy]

theorem thresholds_recovery (hl : Hard dimension) (M J L : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ g : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Secret i,
        (∀ o, Builds (carryWires i (carryMod i) (lowLength i) (upperLength i))
          {fun X ↦ g X o} (L.eval i)) →
        (∀ o, ThresholdFamily i M J (fun X ↦ g X o)) →
        1 - coarseLoss i (coarseUnit i) g (rootRadius i) ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := thresholds_pseudorandom hl (size*M) J (testCost L)
  obtain ⟨δ,hδ,ht⟩ := affine_pseudorandom hl 0 (testCost L)
  obtain ⟨η,hη,ha⟩ := affine_accept_small hl 0 L
  refine ⟨_,negligible_ofReal_add hε (negligible_ofReal_add hδ hη),?_⟩
  filter_upwards [h,ht,ha] with i hi' ht' ha'
  intro g hg hf
  have hv := validate_low_gates i g L hg (rootRadius i)
  have hp : PlanSize i (u := carryMod i) (lowLength i) (upperLength i)
      ((0 : Polynomial ℕ).eval i) (fun _ ↦ 0) := by
    rw [Polynomial.eval_zero]
    exact flat_plan i _ _ _
  have hu := (abs_le.mp (hi' _ hv (validation_family i M J g _ hf))).2
  have hd := (abs_le.mp (ht' _ _ hp hv)).1
  have hb := ha' _ _ hp hg
  linarith only [hu,hd,hb,genuine_complete i g (coarseUnit i) (rootRadius i)]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
