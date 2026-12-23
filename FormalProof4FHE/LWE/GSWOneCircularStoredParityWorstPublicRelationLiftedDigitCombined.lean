import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitModular

/-! # A necessary combination of two distinct high-digit responses -/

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

/-- An analytical restriction of G. Computing the cardinality is not charged
to G, and no efficiency claim is made for this restriction. -/
noncomputable def many (G : Algorithm k) : Algorithm k := fun T ↦
  if 2^(N-k) < (answers k G (extract k T)).card then G T else 0

theorem divide (G : Algorithm k) :
    success k G = success k (restrict k G (2^(N-k))) + success k (many k G) := by
  rw [original,original,original,← expectation_add]
  apply congrArg (expectation _)
  funext s
  rw [← expectation_add]
  apply congrArg (expectation _)
  funext X
  have hz : ¬validVec k (table k X) 0 := fun h ↦ h.1 rfl
  unfold good restrict many
  rw [extract_table]
  rcases le_or_gt (answers k G X).card (2^(N-k)) with h|h
  · rw [ite_eq_left h,ite_eq_right (not_lt.mpr h),ite_eq_right hz,add_zero]
  rw [ite_eq_right (not_le.mpr h),ite_eq_left h,ite_eq_right hz,zero_add]

theorem many_iff (G : ∀ j, Algorithm j) :
    negligible (fun j ↦ ENNReal.ofReal (success j (G j))) ↔
      negligible (fun j ↦ ENNReal.ofReal (success j (many j (G j)))) := by
  constructor
  · intro h
    refine negligible_of_le ?_ h
    intro j
    apply ENNReal.ofReal_le_ofReal
    conv_rhs => rw [divide]
    apply le_add_of_nonneg_left
    unfold success expectation
    exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg
      (by dsimp only; split <;> norm_num)
  intro h
  refine negligible_of_le ?_ (negligible_ofReal_add (few_negligible G) h)
  intro j
  exact ENNReal.ofReal_le_ofReal (divide j _).le

theorem failure_iff (hl : Hard dimension) :
    ¬Circular ↔
    ∃ (B : Polynomial ℕ) (G : ∀ j, Algorithm j), (∀ j, FitsAll j (G j) (B.eval j)) ∧
      ∀ (C P Q : Polynomial ℕ) (H : ∀ j, Fin (P.eval j + 1) → Algorithm j),
        (∀ j i, FitsAll j (H j i) (C.eval j)) →
        ¬negligible (fun j ↦ ENNReal.ofReal (rare j (many j (G j)) (H j) (Q.eval j))) := by
  rw [failure_iff_matrix hl]
  constructor
  · rintro ⟨B,G,hg,hs⟩
    refine ⟨B,G,hg,?_⟩
    intro C P Q H hh
    exact mt ((many_iff G).trans (rare_iff hl C P Q _ H hh)).mpr hs
  rintro ⟨B,G,hg,hs⟩
  exact ⟨B,G,hg,fun h ↦ hs B 0 1 (fun j _ ↦ G j) (fun j _ ↦ hg j)
    ((rare_iff hl B 0 1 _ _ (fun j _ ↦ hg j)).mp ((many_iff G).mp h))⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse
