import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutMaskNear

/-! # Exhaustive consistency reads every label on almost all masks -/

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


noncomputable def exhaustiveCut (b : ℕ) (X : System k) := decide (∃ s, consistent k s X b)

theorem exhaustive_sound (b : ℕ) : soundTest k (exhaustiveCut k b) b :=
  fun _ h ↦ of_decide_eq_true h

theorem near_of_consistent (hk : 1 ≤ k) (s t : Secret k) (b : ℕ) (C : Coefficients k)
    (e : NoiseT) (he : ∀ j, (LatticeCrypto.centeredRepr (e j)).natAbs ≤ b)
    (v : Edge k → Bool) (h : consistent k t (cutSystem k C s e v) b) :
    maskNear k s t (2*b) C := by
  intro j
  have ht := close_of_consistent k b t _ h j
  have hn : (LatticeCrypto.centeredRepr (folded k (e j))).natAbs ≤ 2*b := by
    rw [two_mul]
    exact (lower_norm k _).trans ((centeredRepr_add_natAbs_le _ _).trans
      (Nat.add_le_add (he j) (he j)))
  have hr : rowResidue k t j (plainCut k C s 0 j) =
      rowResidue k t j (cutSystem k C s e v j) - folded k (e j) := by
    simp only [rowResidue,plainCut,cutSystem,residual,Pi.zero_apply,map_add,map_sub,
      Bool.false_eq_true,ite_false,sub_zero,add_zero]
    split <;> simp [folded_half k hk] <;> abel
  unfold closeRow
  rw [hr,two_mul (2*b)]
  exact (centeredRepr_sub_natAbs_le _ _).trans (Nat.add_le_add ht hn)

theorem exhaustive_reads (hk : 1 ≤ k) (b : ℕ) (hb : 4*b < radixSize k)
    (C : Coefficients k) (h : ∀ s t, s ≠ t → ¬maskNear k s t (2*b) C) :
    readsCut k (exhaustiveCut k b) b C := by
  intro s e he v
  constructor
  · intro ha
    obtain ⟨t,ht⟩ := exhaustive_sound k b _ ha
    by_cases hs : s = t
    · subst t; exact only_true_cut k hk b hb C s e he v ht
    exact (h s t hs (near_of_consistent k hk s t b C e he v ht)).elim
  rintro rfl
  apply decide_eq_true
  exact ⟨s,fun j ↦ by simpa only [cut_phase k hk,sub_self,zero_add] using he j⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
