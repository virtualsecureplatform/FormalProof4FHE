import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileCounting

/-! # Security for input-dependent logarithmic covers and the remaining recovery event -/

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


open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

def allowance (c : ℕ) := Nat.log 2 (k+1) * c

theorem cost (c : ℕ) : 2^(allowance k c) ≤ ((Polynomial.X+1)^c).eval k := by
  rw [allowance,pow_mul,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
  exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (Nat.succ_ne_zero k)) _

theorem covered_secure (hl : Hard depth) (B : Polynomial ℕ)
    (F : ∀ j, Guess j) (hf : ∀ j, Fits j (F j) (B.eval j)) (d c : ℕ) :
    negligible (fun j ↦ ENNReal.ofReal (coveredSuccess j (F j) d (allowance j c))) :=
  negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal
    (finite_cover j (F j) d _ (cost j c)))
    (scaled ((Polynomial.X+1)^c) (close_secure hl B F hf d))

def sparse (d c : ℕ) (X : Batch k) : Prop :=
  ∃ T, certifies k f d X T ∧ (pairs k T).card ≤ scale k ^ 6 * (allowance k c + 1)

theorem sparse_secure (hl : Hard depth) (B : Polynomial ℕ)
    (F : ∀ j, Guess j) (hf : ∀ j, Fits j (F j) (B.eval j)) (d c : ℕ) :
    negligible (fun j ↦ ENNReal.ofReal (mass j (fun s X ↦
      F j (storeTranscript (native j) (n := dimension j) (p := publicSamples j) X) = s ∧
        sparse j (F j) d c X))) := by
  refine negligible_of_le ?_ (covered_secure hl B F hf d c)
  intro j
  apply ENNReal.ofReal_le_ofReal
  apply Finset.expect_le_expect
  intro s _
  apply Span.mono_E
  intro X
  split
  next h =>
    obtain ⟨hs,T,ht,hc⟩ := h
    split
    · exact le_rfl
    next hn => exact False.elim (hn ⟨hs,sparse_cover j (F j) d _ X T ht hc⟩)
  split <;> norm_num

noncomputable def uncovered (d c : ℕ) :=
  mass k (fun s X ↦ f (save X) = s ∧ ¬covered k f d (allowance k c) X)

theorem partition (d c : ℕ) :
    wins k f = coveredSuccess k f d (allowance k c) + uncovered k f d c := by
  rw [mean_score,SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
    coveredSuccess,uncovered,mass,mass,← Finset.expect_add_distrib]
  apply Finset.expect_congr rfl
  intro s _
  rw [score,chance,← RandomCheck.indicator,expectation_map,← expectation_add]
  apply congrArg (expectation _)
  funext X
  by_cases h : covered k f d (allowance k c) X <;> simp [h,eq_comm]

theorem circular_iff_uncovered (hl : Hard depth) (d c : ℕ) :
    Circular ↔ ∀ (B : Polynomial ℕ) (F : ∀ j, Guess j), (∀ j, Fits j (F j) (B.eval j)) →
      negligible (fun j ↦ ENNReal.ofReal (uncovered j (F j) d c)) := by
  rw [circular_iff_oneWay (Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension depth_le hl)]
  constructor
  · intro hw B F hf
    refine negligible_of_le ?_ (hw B F hf)
    intro j
    apply ENNReal.ofReal_le_ofReal
    rw [partition j _ d c]
    apply le_add_of_nonneg_left
    apply Finset.expect_nonneg
    intro s _
    apply Disclosure.Selective.nonneg_mean
    intro X
    split <;> norm_num
  intro hh B F hf
  refine negligible_of_le ?_ (negligible_ofReal_add (covered_secure hl B F hf d c) (hh B F hf))
  intro j
  rw [partition j _ d c]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
