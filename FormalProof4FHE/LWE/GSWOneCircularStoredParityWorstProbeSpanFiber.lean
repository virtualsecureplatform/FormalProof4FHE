import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstProbeSpanSweep

/-! # Parity of a binary affine system depends only on its matrix -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable {n m r t : ℕ}
local notation "B" i:arg => Prediction.Bits i

abbrev Square (n : ℕ) := Fin n → B n
noncomputable def unitCol (i : Fin n) : B n := fun j ↦ @decide (j = i) (Classical.propDecidable _)

noncomputable def full (A : Square n) := decide (∀ i, member A (unitCol i) = true)

theorem full_iff (A : Square n) : full A = true ↔ Function.Surjective (encode A) := by
  rw [full,decide_eq_true_eq]
  refine ⟨fun h y ↦ ?_,fun h i ↦ accept_of_encoded A _ (h _)⟩
  by_contra hn
  have hf : member A y = false := by simp [member,hn]
  obtain ⟨u,hu,hc⟩ := separator A y hf
  have hz : u = origin n := by
    funext i
    have hi := h i
    simp only [member,decide_eq_true_eq] at hi
    obtain ⟨c,hc'⟩ := hi
    have hq : form u (unitCol i) = false := by
      rw [← hc',form_encode,show (fun i ↦ form u (A i)) = origin n from funext hc,form_zero]
    unfold unitCol at hq
    rw [form_comm,form,dot_unit,ite_eq_left (Finset.mem_univ _)] at hq
    exact hq
  rw [hz,form_comm,form_zero] at hu
  contradiction

theorem sweep_fiber (A : Square n) (b : B n) :
    sweep (fun a ↦ decide (encode A a = b)) = full A := by
  by_cases h : Function.Injective (encode A)
  · have hs := Finite.injective_iff_surjective.mp h
    obtain ⟨x,rfl⟩ := hs b
    rw [(full_iff A).mpr hs]
    refine Eq.trans ?_ (sweep_single x true)
    apply congrArg sweep
    funext i
    by_cases hi : i = x <;> simp [h.eq_iff,hi]
  obtain ⟨a,b',he,hn⟩ := Function.not_injective_iff.mp h
  have hf : full A = false := Bool.eq_false_iff.mpr fun ht ↦
    h (Finite.injective_iff_surjective.mpr ((full_iff A).mp ht))
  rw [hf]
  let τ := fun x ↦ plus x (plus a b')
  apply sweep_cancel _ τ
  · intro x
    funext i
    simp [τ,plus]
  · intro x hx
    apply hn
    funext i
    have hi := congrFun hx i
    simp [τ,plus] at hi
    revert hi
    cases x i <;> cases a i <;> cases b' i <;> decide
  intro x
  have hi : encode A (τ x) = encode A x := by
    funext j
    change form (plus x (plus a b')) (fun i ↦ A i j) = form x (fun i ↦ A i j)
    rw [form_comm,form_add,form_add,form_comm _ a,form_comm _ b',form_comm _ x]
    change (encode A x j ^^ (encode A a j ^^ encode A b' j)) = _
    rw [he,Bool.xor_self,Bool.xor_false]
    rfl
  rw [hi]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
