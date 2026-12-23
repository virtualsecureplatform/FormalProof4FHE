import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutProbeColumn

/-! # One separation event for every query to the membership circuit -/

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



def distinctMasks (b : ℕ) (A : Coefficients k) :=
  ∀ s t, s ≠ t → ¬maskNear k s t (2*b) (A + incident k)

theorem probe_near (hk : 1 ≤ k) (A : Coefficients k) (s t : Secret k) (e : NoiseT)
    (b : ℕ) (he : ∀ j, (LatticeCrypto.centeredRepr (e j)).natAbs ≤ b)
    (i : Fin N) (a : ℕ)
    (hc : consistent k t (addRows k (probeOffset k i a) (equations k A s e)) b) :
    maskNear k s t (2*b) (A + incident k) := by
  intro j
  have ht := close_of_consistent k b t _ hc j
  unfold closeRow at ht ⊢
  rw [probe_residue] at ht
  have hn : (LatticeCrypto.centeredRepr (folded k (e j))).natAbs ≤ 2*b := by
    rw [two_mul]
    exact (lower_norm k _).trans ((centeredRepr_add_natAbs_le _ _).trans
      (Nat.add_le_add (he j) (he j)))
  have hr : rowResidue k t j (plainCut k (A + incident k) s 0 j) =
      rowResidue k t j (equations k A s e j) - folded k (e j) := by
    simp only [rowResidue,plainCut,cutSystem,residual,equations,Pi.zero_apply,Pi.add_apply,
      add_sub_cancel_right,dotProduct_add,cut_identity k hk,map_add,map_sub,
      Bool.false_eq_true,ite_false,sub_zero,add_zero]
    split <;> simp [folded_half k hk] <;> abel
  rw [hr,two_mul (2*b)]
  exact (centeredRepr_sub_natAbs_le _ _).trans (Nat.add_le_add ht hn)

private theorem translate_event {α : Type} [AddCommGroup α] [Fintype α]
    (P : α → Prop) [DecidablePred P] (z : α) :
    (𝔼 A, if P (A + z) then (0:ℝ) else 1) =
      𝔼 A, if P A then (0:ℝ) else 1 :=
  Fintype.expect_equiv (Equiv.addRight z) _ _ (fun _ ↦ rfl)

theorem distinct_masks_bound (hk : 3 ≤ k) (b : ℕ) (hb : (4*(2*b)+2)*2 ≤ radixSize k) :
    (𝔼 A, if distinctMasks k b A then (0:ℝ) else 1) ≤ 1/(2:ℝ)^N := by
  let P := fun C ↦ ∀ s t, s ≠ t → ¬maskNear k s t (2*b) C
  have hu : (𝔼 A, if distinctMasks k b A then (0:ℝ) else 1) =
      𝔼 C, if P C then (0:ℝ) else 1 := by
    rw [← translate_event P (incident k)]
    apply Finset.expect_congr rfl
    intro A _
    exact if_congr Iff.rfl rfl rfl
  rw [hu]
  let G := fun (z : Secret k × Secret k) C ↦
    if z.1 ≠ z.2 ∧ maskNear k z.1 z.2 (2*b) C then (1:ℝ) else 0
  refine le_trans (b := 𝔼 C, ∑ z, G z C) (Finset.expect_le_expect ?_) ?_
  · intro C _
    have hn (z) (_ : z ∈ Finset.univ) : 0 ≤ G z C := by unfold G; split <;> norm_num
    unfold P
    split
    · exact Finset.sum_nonneg hn
    rename_i hh
    have hx := hh
    push Not at hx
    obtain ⟨s,t,hne,ht⟩ := hx
    refine le_trans ?_ (Finset.single_le_sum hn (Finset.mem_univ (s,t)))
    simp [G,hne,ht]
  rw [Finset.expect_sum_comm]
  refine le_trans (b := ∑ _z : Secret k × Secret k, (1:ℝ)/2^E₀)
    (Finset.sum_le_sum ?_) (le_trans ?_ (table_tiny k hk))
  · rintro ⟨s,t⟩ _
    by_cases he : s = t
    · simp [G,he]
    simpa only [G,he,ne_eq,not_false_eq_true,true_and] using near_small k s t he (2*b) hb
  simp [tableCost,packCost,Secret,mul_assoc]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
