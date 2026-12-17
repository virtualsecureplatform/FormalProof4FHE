import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstProbeSpanDense

/-! # Separation by an output parity -/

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

def form (a b : B n) := dot Finset.univ a b

theorem form_comm (a b : B n) : form a b = form b a := by
  unfold form dot
  simp_rw [Bool.and_comm (a _) (b _)]

theorem form_add (a b c : B n) : form a (plus b c) = (form a b ^^ form a c) := by
  rw [form_comm a,form_comm a b,form_comm a c]
  exact dot_add _ _ _ _

theorem form_zero (a : B n) : form a (origin n) = false := by
  have h := form_add a (origin n) (origin n)
  rw [show plus (origin n) (origin n) = origin n by funext i; rfl] at h
  simpa using h

theorem dot_fin (T : Finset (Fin m)) (i : Fin m) (hi : i ∉ T) (a b : B m) :
    dot (insert i T) a b = ((a i && b i) ^^ dot T a b) := by
  simp [dot,Finset.fold_insert hi]

theorem form_encode (A : Fin m → B n) (c : B m) (u : B n) :
    form u (encode A c) = form c (fun i ↦ form u (A i)) := by
  suffices ∀ T : Finset (Fin m), form u (fun j ↦ dot T c (fun i ↦ A i j)) =
      dot T c (fun i ↦ form u (A i)) from this Finset.univ
  intro T
  induction T using Finset.induction_on with
  | empty =>
    simp only [dot,Finset.fold_empty]
    exact form_zero u
  | @insert i T hi ih =>
    simp only [dot_fin T i hi]
    cases c i
    · simp [ih]
    simp only [Bool.true_and]
    exact (form_add u (A i) (fun j ↦ dot T c (fun i ↦ A i j))).trans (by rw [ih])

def character (b : Bool) : ℤ := if b then -1 else 1

theorem orthogonal (x : B n) :
    (∑ u : B n, character (form u x)) = if x = origin n then (Fintype.card (B n) : ℤ) else 0 := by
  split
  next h => simp [h,form_zero,character]
  next h =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    have hu : form (unit i) x = true := by
      have hx : x i = true := by simpa [origin] using hi
      convert (dot_unit Finset.univ i x).trans ((ite_eq_left (Finset.mem_univ i)).trans hx) using 2
      unfold form
      congr 1
      funext l
      simp [unit]
    let σ := Function.Involutive.toPerm (plus (unit i)) (by
      intro u
      funext j
      simp [plus])
    have he : (∑ u : B n, character (form u x)) = ∑ u : B n, -character (form u x) := by
      refine Fintype.sum_equiv σ _ _ fun u ↦ ?_
      change character _ = -character (form (plus (unit i) u) x)
      rw [show form (plus (unit i) u) x = (form (unit i) x ^^ form u x) from dot_add _ _ _ _,hu]
      cases form u x <;> decide
    rw [Finset.sum_neg_distrib] at he
    omega

theorem separator (A : Fin m → B n) (y : B n) (h : member A y = false) :
    ∃ u, form u y = true ∧ ∀ i, form u (A i) = false := by
  have hn (c : B m) : plus y (encode A c) ≠ origin n := by
    intro he
    have hh : encode A c = y := by
      funext i
      have hv := congrFun he i
      simp [plus,origin] at hv
      exact hv.symm
    have hm := accept_of_encoded A y ⟨c,hh⟩
    simp [h] at hm
  by_contra hx
  let f := fun u : B n ↦ ∑ c : B m, character (form u (plus y (encode A c)))
  have law (u : B n) : f u =
      if (fun i ↦ form u (A i)) = origin m then (Fintype.card (B m) : ℤ) else 0 := by
    have hu : (fun i ↦ form u (A i)) = origin m → form u y = false := by
      intro he
      exact Bool.eq_false_iff.mpr fun hy ↦ hx ⟨u,hy,fun i ↦ congrFun he i⟩
    unfold f
    simp only [form_add,form_encode]
    cases hy : form u y
    · simp only [Bool.false_xor,orthogonal]
    have hh := mt hu (by simp [hy])
    rw [ite_eq_right hh]
    have he (b : Bool) : character (true ^^ b) = -character b := by cases b <;> decide
    simp only [he,Finset.sum_neg_distrib,orthogonal,ite_eq_right hh,neg_zero]
  have hp : 0 < ∑ u : B n, f u := by
    apply Finset.sum_pos'
    · intro u _
      rw [law]
      split <;> positivity
    refine ⟨origin n,Finset.mem_univ _,?_⟩
    have he : (fun i ↦ form (origin n) (A i)) = origin m := by
      funext i
      rw [form_comm,form_zero]
      rfl
    rw [law,ite_eq_left he]
    positivity
  unfold f at hp
  rw [Finset.sum_comm] at hp
  simp only [orthogonal,hn,ite_false,Finset.sum_const_zero,lt_self_iff_false] at hp

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
