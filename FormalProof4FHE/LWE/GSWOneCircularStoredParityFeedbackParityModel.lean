import FormalProof4FHE.LWE.GSWOneCircularStoredParityFeedbackParitySpace

/-! # Finding directions of constant difference from public evaluations -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Eliminate.ParitySpace
open Prediction

variable {n : ℕ}


variable (g : Map n) (D : Finset (Bits n))

def change (z x : Bits n) := plus (g (plus z x)) (g x)

def Factors (P : Map n) : Prop :=
  ∀ x y, P x = P y → ∀ z, change g z x = change g z y

def SmallImage (b : ℕ) : Prop :=
  ∃ P : Map n, Flat P ∧ (Finset.univ.image P).card ≤ b ∧ Factors g P

theorem factors {P L H : Map n} (hp : Flat P) (hl : Flat L)
    (he : ∀ x, g x = plus (L x) (H (P x))) : Factors g P := by
  intro x y h z
  unfold change
  simp only [he,plus,hp z x _,hp z y _,hl z x _,hl z y _,h]
  funext i
  simp [mix,origin,Bool.xor_left_comm,Bool.xor_comm]

def Constant (z : Bits n) := ∀ x, change g z x = change g z (origin n)

theorem combine {x y : Bits n} (hx : Constant g x) (hy : Constant g y) :
    Constant g (plus x y) := by
  have step (a : Bits n) : change g (plus x y) a =
      plus (change g x (origin n)) (change g y (origin n)) := by
    rw [← hx (plus y a),← hy a]
    unfold change
    rw [assoc]
    funext i
    simp [plus,mix,origin,Bool.xor_left_comm,Bool.xor_comm]
  exact fun a ↦ (step a).trans (step _).symm

def Pass (z : Bits n) := ∀ x ∈ D, change g z x = change g z (origin n)

noncomputable def pick (i : Fin n) : List (Bits n) → Bits n
  | [] => origin n
  | a :: l => if Pass g D (plus (unit i) a) then a else pick i l

noncomputable def dir (i : Fin n) := pick g D i D.toList

variable {g D} {P : Map n} (hp : Flat P) (hf : Factors g P) (hh : Hits P D)

include hp hf hh in
theorem direction (i : Fin n) :
    dir g D i ∈ D ∧ Constant g (plus (unit i) (dir g D i)) := by
  have sel (l : List (Bits n)) (hl : ∃ a ∈ l, Pass g D (plus (unit i) a)) :
      pick g D i l ∈ l ∧ Pass g D (plus (unit i) (pick g D i l)) := by
    induction l with
    | nil => simp at hl
    | cons a l ih =>
      rw [pick]
      split
      next h => exact ⟨by simp,h⟩
      next h =>
        obtain ⟨b,hb,he⟩ := hl
        rcases List.mem_cons.mp hb with rfl | hb
        · exact (h he).elim
        obtain ⟨hm,ht⟩ := ih ⟨b,hb,he⟩
        exact ⟨List.mem_cons_of_mem _ hm,ht⟩
  have existsPass : ∃ a ∈ D.toList, Pass g D (plus (unit i) a) := by
    obtain ⟨a,ha,h⟩ := hh (unit i)
    refine ⟨a,Finset.mem_toList.mpr ha,?_⟩
    intro x _
    have he : P (plus (unit i) a) = P (origin n) := by
      rw [plus,hp _ _ _,h]
      funext j
      simp [mix]
    have he' := hf _ _ he x
    unfold change at he' ⊢
    rw [zero,commute x] at he'
    rw [zero]
    funext j
    have ht := congrFun he' j
    simp only [plus,mix,origin,Bool.xor_false] at ht ⊢
    have hb (a b c d : Bool) : (a ^^ b) = (c ^^ d) → (a ^^ c) = (b ^^ d) := by decide +revert
    exact hb _ _ _ _ ht
  obtain ⟨hm,ht⟩ := sel _ existsPass
  refine ⟨Finset.mem_toList.mp hm,?_⟩
  intro x
  obtain ⟨y,hy,he⟩ := hh x
  exact (hf _ _ he.symm _).trans (ht _ hy)

variable (g D)
noncomputable def offset : List (Fin n) → Map n
  | [] => fun _ ↦ origin n
  | i :: I => fun x ↦ if x i then plus (dir g D i) (offset I x) else offset I x

noncomputable def tag := offset g D (indices n)
noncomputable def model (a : Bits n) (x : Bits n) := g (plus (plus x (tag g D x)) a)

theorem tag_flat : Flat (tag g D) := by
  suffices ∀ I, Flat (offset g D I) from this _
  intro I
  induction I with
  | nil => intro x y z; funext i; simp [offset,mix]
  | cons i I ih =>
    intro x y z
    have hb (a b c : Bool) (v r s t : Bits n) :
        (if a ^^ b ^^ c then plus v (mix r s t) else mix r s t) =
          mix (if a then plus v r else r) (if b then plus v s else s)
            (if c then plus v t else t) := by
      funext j
      cases a <;> cases b <;> cases c <;>
        simp [plus,mix,origin,Bool.xor_left_comm,Bool.xor_comm]
    simp only [offset,ih x y z]
    exact hb _ _ _ _ _ _ _

variable {g D} (hd : Space D)
include hp hf hh hd in
theorem member (x : Bits n) : tag g D x ∈ D := by
  suffices ∀ I, offset g D I x ∈ D from this _
  intro I
  induction I with
  | nil => exact hd.base
  | cons i I ih =>
    simp only [offset]
    split
    · exact hd.add _ (direction hp hf hh i).1 _ ih
    exact ih

include hp hf hh in
theorem period (x : Bits n) : Constant g (plus x (tag g D x)) := by
  let clip := fun I : List (Fin n) ↦ fun j ↦ if j ∈ I then x j else false
  suffices ∀ I, I.Nodup → Constant g (plus (clip I) (offset g D I x)) by
    simpa [clip,tag,indices] using this _ (List.nodup_finRange n)
  intro I hi
  induction I with
  | nil =>
    have he : clip [] = origin n := by funext j; simp [clip,origin]
    simp only [he,offset,zero]
    intro y
    simp [change,commute (origin n)]
  | cons i I ih =>
    obtain ⟨hne,ht⟩ := List.nodup_cons.mp hi
    simp only [offset]
    cases hx : x i
    · have he : clip (i :: I) = clip I := by
        funext j
        by_cases h : j = i <;> simp [clip,h,hne,hx]
      rw [he]
      exact ih ht
    have he : plus (clip (i :: I)) (plus (dir g D i) (offset g D I x)) =
        plus (plus (unit i) (dir g D i)) (plus (clip I) (offset g D I x)) := by
      funext j
      by_cases h : j = i <;>
        simp [clip,h,hne,hx,plus,unit,mix,origin,Bool.xor_left_comm,Bool.xor_comm]
    simp only [he,ite_true]
    exact combine g (direction hp hf hh i).2 (ih ht)

include hp hf hh in
theorem model_flat (a : Bits n) : Flat (model g D a) := by
  intro x y z
  let u := fun t ↦ plus t (tag g D t)
  have he : plus (u (mix x y z)) a = plus (u x) (plus (u y) (plus (u z) a)) := by
    funext i
    simp [u,tag_flat g D x y z,plus,mix,origin,Bool.xor_left_comm,Bool.xor_comm]
  have h (t b : Bits n) : g (plus (u t) b) =
      plus (plus (g (plus (u t) a)) (g a)) (g b) := by
    have ht := (period hp hf hh t b).trans (period hp hf hh t a).symm
    change plus (g (plus (u t) b)) (g b) = plus (g (plus (u t) a)) (g a) at ht
    rw [← ht,commute _ (g b),commute _ (g b),cancel]
  change g (plus (u (mix x y z)) a) = mix (g (plus (u x) a)) (g (plus (u y) a)) (g (plus (u z) a))
  rw [he,h x,h y]
  funext i
  simp [plus,mix,origin,Bool.xor_left_comm,Bool.xor_comm]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Eliminate.ParitySpace
