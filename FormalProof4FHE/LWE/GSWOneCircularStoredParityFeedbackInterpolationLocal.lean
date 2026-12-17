import FormalProof4FHE.LWE.GSWOneCircularStoredParityFeedbackInterpolationGates

/-! # Nonlinearity on an unknown set of input coordinates -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Eliminate.Interpolation
open Prediction

variable {n : ℕ} (g : Map n)


open BinaryTemplates (Agree)

def Local (b : ℕ) : Prop :=
  ∃ (T : Finset (Fin n)) (L H : Map n), 2^T.card ≤ b ∧ Flat L ∧
    (∀ x y, Agree x T y → H x = H y) ∧ ∀ x i, g x i = (L x i ^^ H x i)

theorem reconstruct {L : Map n} (hl : Flat L) (I : List (Fin n)) (hi : I.Nodup)
    (x : Bits n) :
    fit L I x = L (fun i ↦ if i ∈ I then x i else false) := by
  induction I with
  | nil => simp [fit]; rfl
  | cons i I ih =>
    obtain ⟨hne,ht⟩ := List.nodup_cons.mp hi
    let y := fun j ↦ if j ∈ I then x j else false
    cases hx : x i
    · have he : (fun j ↦ if j ∈ i :: I then x j else false) = y := by
        funext j
        by_cases hj : j = i <;> simp [y,hj,hne,hx]
      rw [he]
      funext l
      simp [fit,hx,ih ht,y]
    have he : (fun j ↦ if j ∈ i :: I then x j else false) = mix y (origin n) (unit i) := by
      funext j
      by_cases hj : j = i <;> simp [y,hj,hne,hx,mix,unit,origin]
    rw [he,hl y _ _]
    funext l
    simp [fit,hx,ih ht,y,mix]

theorem match_model {T : Finset (Fin n)} {L H : Map n} (hl : Flat L)
    (hh : ∀ x y, Agree x T y → H x = H y)
    (he : ∀ x i, g x i = (L x i ^^ H x i)) (s a : Bits n) (ha : Agree s T a) :
    model g s a = g a := by
  have h (I : List (Fin n)) (l : Fin n) :
      (fit g I a l ^^ fit g I s l) = (fit L I a l ^^ fit L I s l) := by
    induction I with
    | nil => simp [fit]
    | cons i I ih =>
      have hu : ((a i && (g (origin n) l ^^ g (unit i) l)) ^^
          (s i && (g (origin n) l ^^ g (unit i) l))) =
          ((a i && (L (origin n) l ^^ L (unit i) l)) ^^
          (s i && (L (origin n) l ^^ L (unit i) l))) := by
        by_cases hi : i ∈ T
        · simp [ha i hi]
        have hz : H (origin n) = H (unit i) := by
          apply hh
          intro j hj
          simp [unit,origin,show j ≠ i from fun e ↦ hi (e ▸ hj)]
        simp [he,hz,Bool.xor_left_comm,Bool.xor_comm]
      have hb (p q r t : Bool) : ((p ^^ q) ^^ (r ^^ t)) = ((p ^^ r) ^^ (q ^^ t)) := by decide +revert
      simp only [fit]
      rw [hb,ih,hu,← hb]
  have hL (x) : fit L (indices n) x = L x := by
    rw [reconstruct hl (indices n) (List.nodup_finRange n)]
    simp [indices]
  funext l
  unfold model mix
  rw [h,hL,hL,he,he,hh s a ha]
  simp [Bool.xor_left_comm,Bool.xor_comm]

theorem restriction (s : Bits n) (hs : g s = s) (T : Finset (Fin n))
    (ha : ∀ a, Agree s T a → model g s a = g a) :
    1 ≤ (2:ℝ)^T.card * Degree.mass (inside g s) := by
  let R := solve (model g s)
  let label := fun x : Bits n ↦ fun i : T ↦ R x i.val
  let score := fun (y : T → Bool) (x : Bits n) ↦ if label x = y then (1:ℝ) else 0
  have hm : model g s s = s := (through g s).trans hs
  have hf := flat g s
  have hb (y : T → Bool) : (𝔼 x, score y x) ≤ Degree.mass (inside g s) := by
    by_cases hy : ∃ b, label b = y
    · obtain ⟨b,rfl⟩ := hy
      have he : Degree.mass (inside g s) =
          𝔼 x, Degree.bit (inside g s (mix x s (R b))) :=
        (Fintype.expect_equiv (exchange s (R b)) _ _ (fun _ ↦ rfl)).symm
      rw [he]
      apply Finset.expect_le_expect
      intro x _
      by_cases hx : label x = label b
      · have hh : Agree s T (R (mix x s (R b))) := by
          have ht : Stable (model g s) R := (invariant hf hm (indices n)).1.stable
          rw [ht s (R b) hm (fixed hf hm b)]
          intro i hi
          have hu : R x i = R b i := congrFun hx ⟨i,hi⟩
          simp [mix,hu,Bool.xor_left_comm,Bool.xor_comm]
        have hu := ha _ hh
        simp only [score,hx,ite_true,inside,agrees,Degree.bit,decide_eq_true_eq]
        exact le_of_eq (ite_eq_left hu).symm
      simp only [score,ite_eq_right hx,Degree.bit]
      split <;> norm_num
    apply Finset.expect_le_expect
    intro x _
    simp only [score,ite_eq_right (show label x ≠ y from fun h ↦ hy ⟨x,h⟩),Degree.bit]
    split <;> norm_num
  have h := Finset.sum_le_sum (s := Finset.univ) (fun y _ ↦ hb y)
  rw [← Finset.expect_sum_comm] at h
  simpa [score,Fintype.card_fun] using h

theorem local_bound (s : Bits n) (hs : g s = s) (b : ℕ) (hc : Local g b) :
    1 ≤ ((b:ℝ) * b) * average g s := by
  obtain ⟨T,L,H,ht,hl,hh,he⟩ := hc
  have ha := match_model g hl hh he s
  have h₁ : Degree.Certificate b (agrees g s) :=
    ⟨T.card,_,ht,Degree.subcube s T,⟨s,decide_eq_true (show Agree s T s from fun _ _ ↦ rfl)⟩,
      fun x hx ↦ decide_eq_true (ha x (of_decide_eq_true hx))⟩
  have h₂ : 1 ≤ (b:ℝ) * Degree.mass (inside g s) := by
    apply (restriction g s hs T ha).trans
    refine mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (Finset.expect_nonneg fun x _ ↦ ?_)
    unfold Degree.bit
    split <;> norm_num
  apply le_trans _ (mul_le_mul_of_nonneg_left (lower g s hs) (by positivity))
  rw [mul_mul_mul_comm]
  exact one_le_mul_of_one_le_of_one_le (Degree.lower _ _ h₁) h₂

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Eliminate.Interpolation
