import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstRestore

/-! # Equivalence for polynomially many possible exterior assignments -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open IntervalCover.Circuit.Gates.Decode (unpack)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open GSWBinaryRandomization (transformTranscript)
open Correction.Affine (Secret)
open scoped Classical


open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Restriction
open Correction.Affine (Body)
open Correction.Affine.Rigidity.Public (verify)
open IntervalCover.Circuit.Gates.Validation (checkPoly check_eval deterministic)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (point_mix)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "g" => native k
local notation "PP" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)


local notation "fixedKey" => fixedRealView (p := publicSamples k) (native k)

variable {r : ℕ → ℕ} (e : LayoutAt r k) (b : Bits (dimension k - r k))
local notation "Ext" => Masks (modulus k) (dimension k - r k) M
local notation "L" => HalfAt r k


open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Decode (queryPoly query_eval queryCost)
local notation "off" => (fun _ : Fin (dimension k - r k) ↦ false)
local notation "read" => unpack (native k) (publicSamples k)
local notation "W" => width k


open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

def InnerHard (E : ∀ j, LayoutAt r j) : Prop :=
  ∀ (P : Polynomial ℕ) (D : ∀ j, Decoder r j), (∀ j, innerFits j (D j) (P.eval j)) →
    negligible (fun j ↦ ENNReal.ofReal (innerWins j (E j) (D j)))

variable (E : ∀ j, LayoutAt r j)

theorem shrink_oneWay (h : InnerHard E) : OneWay := by
  intro P F hf
  choose D hd hb using fun j ↦ shrink_average j (F j) (E j) P (hf j)
  exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (hb j)) (h (budget P) D hd)

theorem restore_oneWay (Q : Polynomial ℕ)
    (hq : ∀ᶠ j in Filter.atTop, 2^(dimension j - r j) ≤ Q.eval j)
    (h : OneWay) : InnerHard E := by
  intro P D hd
  have hh := h (queryPoly P) (fun j ↦ restore j (E j) (D j))
    (fun j ↦ restore_size j (E j) P (D j) (hd j))
  refine negligible_of_eventuallyLE ?_ (scaled Q hh)
  filter_upwards [hq] with j hj
  apply ENNReal.ofReal_le_ofReal
  exact (restore_bound j (E j) (D j)).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (wins_pos j _))

theorem circular_iff_inner (hl : Hard dimension) (Q : Polynomial ℕ)
    (hq : ∀ᶠ j in Filter.atTop, 2^(dimension j - r j) ≤ Q.eval j) :
    Circular ↔ InnerHard E :=
  (circular_iff_oneWay hl).trans ⟨restore_oneWay E Q hq,shrink_oneWay E⟩

theorem prior_of_oneWay (h : OneWay) : HardPrior := by
  intro P
  let E : ∀ j, LayoutAt dimension j := fun j ↦ Switch.Slice.whole (dimension j)
  refine ⟨dimension,E,fun j ↦ $ᵗ Secret j,?_⟩
  intro D hd
  have ht := restore_oneWay E 1 (by simp) h P D hd
  simp_rw [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  exact ht

theorem oneWay_iff_prior : OneWay ↔ HardPrior :=
  ⟨prior_of_oneWay,oneWay_of_prior⟩

theorem circular_iff_prior (hl : Hard dimension) : Circular ↔ HardPrior :=
  (circular_iff_oneWay hl).trans oneWay_iff_prior

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst
