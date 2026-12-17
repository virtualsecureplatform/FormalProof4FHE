import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileDistance

/-! # A necessary output sensitivity condition on the original key -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Restriction
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public (verify verified)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "g" => native k
local notation "PP" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "fixedKey" => fixedRealView (p := publicSamples k) (native k) (fresh k)
variable {r : ℕ → ℕ} (e : LayoutAt r k)


local notation "H" => HalfAt r k
local notation "I" => Fin (r k)
local notation "phaseAt" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.phase g PP
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled point_mix signed_prod SignedCost)

/-- The perturbation uses only the proposed answer and an independent guess. -/
noncomputable def feedback (X : Batch k) :=
  𝔼 a, if anyBlock k f a (f (save X)) X then (1:ℝ) else 0

def responsive (m : ℕ) (X : Batch k) : Prop := (m:ℝ) * feedback k f X < 1

noncomputable def insensitive (m : ℕ) :=
  mass k (fun s X ↦ f (save X) = s ∧ ¬responsive k f m X)

noncomputable def sensitive (m : ℕ) :=
  mass k (fun s X ↦ f (save X) = s ∧ responsive k f m X)

theorem insensitive_le (m : ℕ) :
    insensitive k f m ≤ (m:ℝ) * (𝔼 a, exceptionRate k f a) := by
  unfold insensitive exceptionRate mass
  conv_rhs => rhs; rw [Finset.expect_comm]
  rw [Finset.mul_expect]
  apply Finset.expect_le_expect
  intro s _
  unfold expectation
  rw [Finset.expect_sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro X _
  rw [← Finset.mul_expect,mul_left_comm (m:ℝ)]
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  dsimp only
  split
  next h =>
    have ht := le_of_not_gt h.2
    unfold feedback at ht
    rwa [h.1] at ht
  apply mul_nonneg (by positivity)
  apply Finset.expect_nonneg
  intro a _
  split <;> norm_num

theorem insensitive_secure (hl : Hard depth) (B P : Polynomial ℕ)
    (F : ∀ j, Guess j) (hf : ∀ j, Fits j (F j) (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (insensitive j (F j) (P.eval j))) :=
  negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (insensitive_le j (F j) (P.eval j)))
    (scaled P (simultaneous_secure hl B F hf))

theorem decompose (m : ℕ) :
    wins k f = insensitive k f m + sensitive k f m := by
  rw [mean_score,SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
    insensitive,sensitive,mass,mass,← Finset.expect_add_distrib]
  apply Finset.expect_congr rfl
  intro s _
  rw [score,chance,← RandomCheck.indicator,expectation_map,← expectation_add]
  apply congrArg (expectation _)
  funext X
  by_cases h : responsive k f m X <;> simp [h,eq_comm]

theorem circular_iff_sensitive (hl : Hard depth) (P : Polynomial ℕ) :
    Circular ↔ ∀ (B : Polynomial ℕ) (F : ∀ j, Guess j), (∀ j, Fits j (F j) (B.eval j)) →
      negligible (fun j ↦ ENNReal.ofReal (sensitive j (F j) (P.eval j))) := by
  rw [circular_iff_oneWay (Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension depth_le hl)]
  constructor
  · intro hw B F hf
    refine negligible_of_le ?_ (hw B F hf)
    intro j
    apply ENNReal.ofReal_le_ofReal
    rw [decompose j _ (P.eval j)]
    apply le_add_of_nonneg_left
    apply Finset.expect_nonneg
    intro s _
    apply Disclosure.Selective.nonneg_mean
    intro X
    split <;> norm_num
  intro hh B F hf
  refine negligible_of_le ?_ (negligible_ofReal_add (insensitive_secure hl B P F hf) (hh B F hf))
  intro j
  rw [decompose j _ (P.eval j)]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
