import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstProbeSpanParameters

/-! # Third differences outside the three varied coordinates -/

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

open Degree (Low)
variable {n : ℕ} (F : Prediction.Bits n → Prediction.Bits n)

def third (f : Prediction.Bits n → Bool) (i j l : Fin n) := Degree.diff (Degree.diff (Degree.diff f i) j) l

theorem diff_twice (f : Prediction.Bits n → Bool) (i : Fin n) :
    Degree.diff (Degree.diff f i) i = fun _ ↦ false := by
  funext x
  have h : Degree.flip i (Degree.flip i x) = x := by
    funext j
    by_cases hj : j = i <;> simp [Degree.flip,hj]
  simp [Degree.diff,h,Bool.xor_comm]

theorem diff_comm (f : Prediction.Bits n → Bool) (i j : Fin n) :
    Degree.diff (Degree.diff f i) j = Degree.diff (Degree.diff f j) i := by
  funext x
  have h : Degree.flip i (Degree.flip j x) = Degree.flip j (Degree.flip i x) := by
    funext l
    unfold Degree.flip
    split_ifs <;> rfl
  simp [Degree.diff,h,Bool.xor_left_comm]

theorem distinct (f : Prediction.Bits n → Bool) (i j l : Fin n) (x : Prediction.Bits n)
    (h : third f i j l x = true) : ({i,j,l} : Finset (Fin n)).card = 3 := by
  have ha : i ≠ j := by
    rintro rfl
    rw [third,diff_twice] at h
    simp [Degree.diff] at h
  have hb : i ≠ l := by
    rintro rfl
    rw [third,diff_comm f,diff_twice] at h
    contradiction
  have hc : j ≠ l := by
    rintro rfl
    rw [third,diff_twice] at h
    contradiction
  simp [ha,hb,hc]

noncomputable def triples :=
  Finset.univ.filter fun U : Finset (Fin n) ↦
    U.card = 3 ∧ ∃ i j l o x, U = {i,j,l} ∧ o ∉ U ∧ third (fun y ↦ F y o) i j l x = true

def clean (A : Finset (Fin n)) := ∀ U ∈ triples F, ¬ U ⊆ A

variable {r : ℕ} (e : Fin r ⊕ Fin (n-r) ≃ Fin n)
open Restriction

theorem insert_flip (z : Prediction.Bits r) (b : Prediction.Bits (n-r)) (i : Fin r) :
    join e Bool (Degree.flip i z,b) = Degree.flip (e (.inl i)) (join e Bool (z,b)) := by
  funext j
  obtain ⟨a,rfl⟩ := e.surjective j
  cases a <;> simp [join,Degree.flip]

theorem restrict_low (A : Finset (Fin n)) (hA : clean F A)
    (hi : ∀ i, e (.inl i) ∈ A) (o : Fin n) (ho : o ∉ A)
    (b : Prediction.Bits (n-r)) :
    Low 2 (fun z ↦ F (join e Bool (z,b)) o) := by
  intro i j
  by_contra hn
  obtain ⟨l,x,h⟩ := Degree.change _ hn
  let g := fun z ↦ F z o
  have ht : third g (e (.inl i)) (e (.inl j)) (e (.inl l)) (join e Bool (x,b)) = true := by
    simp only [Degree.diff,insert_flip] at h
    exact h
  let U : Finset (Fin n) := {e (.inl i),e (.inl j),e (.inl l)}
  have hu : U ⊆ A := by simp [U,Finset.insert_subset_iff,hi]
  exact hA U (Finset.mem_filter.mpr ⟨Finset.mem_univ _,distinct g _ _ _ _ ht,
    _,_,_,o,_,rfl,fun h ↦ ho (hu h),ht⟩) hu

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
