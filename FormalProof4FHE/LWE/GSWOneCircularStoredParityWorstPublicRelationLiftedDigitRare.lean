import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitRing

/-! # Successful parities must be rare under changes to the active high digits -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (Has)
open PublicRelation.ErrorBits (parity parity_val)
open Correction.Affine (Secret Body)
open Correction.Affine.Digits (active shift payoff rate endpoint)
open Sum (inl inr)
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "W" => width k
local notation "freshKey" => fixedRealView (p := pub) (native k) (fresh k)

open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

variable {r : ℕ}
noncomputable def popularity (G : Algorithm k) (H : Fin (r+1) → Algorithm k) (X : Batch k) :=
  expectation ($ᵗ Body k) fun y ↦ if Covered k G H X y then (1:ℝ) else 0

noncomputable def retained (G : Algorithm k) (H : Fin (r+1) → Algorithm k) (b : ℕ) :=
  expectation ($ᵗ Secret k) fun s ↦ expectation (freshKey s) fun X ↦
    if 1 ≤ (b:ℝ) * popularity k G H X then good k G X else 0

noncomputable def rare (G : Algorithm k) (H : Fin (r+1) → Algorithm k) (b : ℕ) :=
  expectation ($ᵗ Secret k) fun s ↦ expectation (freshKey s) fun X ↦
    if (b:ℝ) * popularity k G H X < 1 then good k G X else 0

theorem scale_E {α : Type} [Fintype α] [DecidableEq α] (p : ProbComp α)
    (c : ℝ) (f : α → ℝ) :
    c * expectation p f = expectation p (fun x ↦ c * f x) := by
  unfold expectation
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ ↦ mul_left_comm _ _ _)

theorem retained_bound (G : Algorithm k) (H : Fin (r+1) → Algorithm k) (b : ℕ) :
    retained k G H b ≤ (b:ℝ) * credit k G H := by
  rw [retained,credit,scale_E]
  apply Span.mono_E
  intro s
  rw [scale_E]
  apply Span.mono_E
  intro X
  by_cases hv : validVec k (table k X) (G (table k X))
  · simp only [good,ite_eq_left hv]
    change (if 1 ≤ (b:ℝ) * popularity k G H X then 1 else 0) ≤ (b:ℝ) * popularity k G H X
    split
    next h => exact h
    apply mul_nonneg (Nat.cast_nonneg _)
    unfold popularity expectation
    exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg
      (by dsimp only; split <;> norm_num)
  simp [good,hv,expectation_const]

theorem split_success (G : Algorithm k) (H : Fin (r+1) → Algorithm k) (b : ℕ) :
    success k G = retained k G H b + rare k G H b := by
  rw [original,retained,rare,← expectation_add]
  apply congrArg (expectation _)
  funext s
  rw [← expectation_add]
  apply congrArg (expectation _)
  funext X
  rcases le_or_gt 1 ((b:ℝ) * popularity k G H X) with h|h
  · simp [h,not_lt.mpr h]
  simp [h,not_le.mpr h]

theorem retained_small (hl : Hard dimension) (B P Q : Polynomial ℕ)
    (G : ∀ j, Algorithm j) (H : ∀ j, Fin (P.eval j + 1) → Algorithm j)
    (hh : ∀ j i, FitsAll j (H j i) (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (retained j (G j) (H j) (Q.eval j))) :=
  negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (retained_bound j _ _ _))
    (scaled Q (credit_small hl B P G H hh))

theorem rare_iff (hl : Hard dimension) (B P Q : Polynomial ℕ)
    (G : ∀ j, Algorithm j) (H : ∀ j, Fin (P.eval j + 1) → Algorithm j)
    (hh : ∀ j i, FitsAll j (H j i) (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (success j (G j))) ↔
      negligible (fun j ↦ ENNReal.ofReal (rare j (G j) (H j) (Q.eval j))) := by
  constructor
  · intro h
    refine negligible_of_le ?_ h
    intro j
    apply ENNReal.ofReal_le_ofReal
    rw [rare,original]
    apply Span.mono_E
    intro s
    apply Span.mono_E
    intro X
    unfold good
    split_ifs <;> norm_num
  intro h
  refine negligible_of_le ?_ (negligible_ofReal_add (retained_small hl B P Q G H hh) h)
  intro j
  exact ENNReal.ofReal_le_ofReal (split_success j _ _ _).le

theorem failure (hl : Hard dimension) (hc : ¬Circular) :
    ∃ (B : Polynomial ℕ) (G : ∀ j, Algorithm j), (∀ j, FitsAll j (G j) (B.eval j)) ∧
      ∀ (C P Q : Polynomial ℕ) (H : ∀ j, Fin (P.eval j + 1) → Algorithm j),
        (∀ j i, FitsAll j (H j i) (C.eval j)) →
        ¬negligible (fun j ↦ ENNReal.ofReal (rare j (G j) (H j) (Q.eval j))) := by
  obtain ⟨B,G,hg,hs⟩ := (failure_iff_matrix hl).mp hc
  exact ⟨B,G,hg,fun C P Q H hh ↦ mt (rare_iff hl C P Q G H hh).mpr hs⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse
