import FormalProof4FHE.LWE.GSWOneCircularStoredParityFeedbackResidual

/-! # Elimination for an affine Boolean fixed-point equation -/

namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Eliminate
open Prediction
open scoped Classical

variable {n : ℕ}
abbrev Map (n : ℕ) := Bits n → Bits n

def mix (x y z : Bits n) : Bits n := fun i ↦ x i ^^ y i ^^ z i

def Flat (g : Map n) : Prop :=
  ∀ x y z, g (mix x y z) = mix (g x) (g y) (g z)

def origin (n : ℕ) : Bits n := fun _ ↦ false
def unit (i : Fin n) : Bits n := fun j ↦ decide (j = i)

def err (g : Map n) (i : Fin n) (x : Bits n) := g x i ^^ x i

theorem linear {g : Map n} (hg : Flat g) (i : Fin n) (x y z : Bits n) :
    err g i (mix x y z) = (err g i x ^^ err g i y ^^ err g i z) := by
  unfold err
  rw [hg x y z]
  simp [mix,Bool.xor_left_comm,Bool.xor_comm]

theorem constant (h : Bits n → Bool)
    (ha : ∀ x y z, h (mix x y z) = (h x ^^ h y ^^ h z))
    (he : ∀ i, h (unit i) = h (origin n)) (x : Bits n) : h x = h (origin n) := by
  let clip := fun T : Finset (Fin n) ↦ fun i ↦ if i ∈ T then x i else false
  suffices ∀ T, h (clip T) = h (origin n) by simpa [clip] using this Finset.univ
  intro T
  induction T using Finset.induction_on with
  | empty => simp [clip]; rfl
  | @insert i T hi ih =>
    cases hx : x i
    · have e : clip (insert i T) = clip T := by
        funext j
        by_cases hj : j = i <;> simp [clip,hj,hx]
      rwa [e]
    have e : clip (insert i T) = mix (clip T) (unit i) (origin n) := by
      funext j
      by_cases hj : j = i <;> simp [clip,hj,hx,hi,mix,unit,origin]
    rw [e,ha,ih,he]
    simp

variable (g : Map n)

def pivot (R : Map n) (i j : Fin n) :=
  err g i (R (origin n)) ^^ err g i (R (unit j))

def nextMap (R : Map n) (i j : Fin n) : Map n := fun x ↦
  if pivot g R i j && err g i (R x) then mix (R x) (R (origin n)) (R (unit j)) else R x

def Stable (R : Map n) : Prop :=
  ∀ s t, g s = s → g t = t → ∀ x, R (mix x s t) = mix (R x) s t

structure Good (R : Map n) (s : Bits n) : Prop where
  flat : Flat R
  keeps : R s = s
  stable : Stable g R

theorem initial (s : Bits n) : Good g id s :=
  ⟨fun _ _ _ ↦ rfl,rfl,fun _ _ _ _ _ ↦ rfl⟩

variable {g} {R : Map n} {s : Bits n}

theorem update_flat (hg : Flat g) (hr : Flat R) (i j : Fin n) :
    Flat (nextMap g R i j) := by
  intro x y z
  simp only [nextMap,hr x y z,linear hg]
  funext l
  have hb (a b c d e f u v w : Bool) :
      (if a && (b ^^ c ^^ d) then ((e ^^ f ^^ u) ^^ v ^^ w) else (e ^^ f ^^ u)) =
        ((if a && b then (e ^^ v ^^ w) else e) ^^
          (if a && c then (f ^^ v ^^ w) else f) ^^
          (if a && d then (u ^^ v ^^ w) else u)) := by decide +revert
  simp only [mix,ite_apply]
  exact hb _ _ _ _ _ _ _ _ _

theorem update (hg : Flat g) (hs : g s = s) (hr : Good g R s) (i j : Fin n) :
    Good g (nextMap g R i j) s := by
  refine ⟨update_flat hg hr.flat i j,?_,?_⟩
  · simp [nextMap,hr.keeps,err,hs]
  intro a b ha hb x
  have he : err g i (mix (R x) a b) = err g i (R x) := by
    rw [linear hg]
    simp [err,ha,hb]
  simp only [nextMap,hr.stable a b ha hb,he]
  split
  · funext l
    simp only [mix]
    simp [Bool.xor_left_comm,Bool.xor_comm]
  rfl

theorem clears (hg : Flat g) (i j : Fin n) (hp : pivot g R i j = true) (x : Bits n) :
    err g i (nextMap g R i j x) = false := by
  simp only [nextMap,hp,Bool.true_and]
  split
  next h =>
    rw [linear hg,h,Bool.xor_assoc,← pivot,hp]
    rfl
  next h => exact Bool.eq_false_iff.mpr h

theorem preserve (hg : Flat g) (i j l : Fin n)
    (h : ∀ x, err g l (R x) = false) (x : Bits n) :
    err g l (nextMap g R i j x) = false := by
  unfold nextMap
  split
  · rw [linear hg,h,h,h]; rfl
  exact h _

def sweep (g : Map n) (R : Map n) (i : Fin n) : List (Fin n) → Map n
  | [] => R
  | j :: J => nextMap g (sweep g R i J) i j

def indices (n : ℕ) := List.finRange n

def reduce (g : Map n) : List (Fin n) → Map n
  | [] => id
  | i :: I => sweep g (reduce g I) i (indices n)

def solve (g : Map n) := reduce g (indices n)

theorem sweep_good (hg : Flat g) (hs : g s = s) (hr : Good g R s) (i : Fin n)
    (J : List (Fin n)) : Good g (sweep g R i J) s := by
  induction J with
  | nil => exact hr
  | cons j J ih => exact update hg hs ih i j

theorem sweep_preserves (hg : Flat g) (i l : Fin n) (h : ∀ x, err g l (R x) = false)
    (J : List (Fin n)) (x : Bits n) : err g l (sweep g R i J x) = false := by
  induction J generalizing x with
  | nil => exact h x
  | cons j J ih => exact preserve hg i j l ih x

theorem cancel {a b : Bool} (h : (a ^^ b) = false) : a = b := by
  cases a <;> cases b <;> simp_all

theorem scanned (hg : Flat g) (R : Map n) (i : Fin n) (J : List (Fin n)) :
    ∀ j ∈ J, err g i (sweep g R i J (unit j)) = err g i (sweep g R i J (origin n)) := by
  induction J with
  | nil => simp
  | cons l J ih =>
    intro j hj
    cases hp : pivot g (sweep g R i J) i l
    · simp only [sweep,nextMap,hp,Bool.false_and,Bool.false_eq_true,ite_false]
      rcases List.mem_cons.mp hj with rfl | h
      · unfold pivot at hp
        exact (cancel hp).symm
      exact ih j h
    simp only [sweep,clears hg i l hp]

theorem row (hg : Flat g) (hs : g s = s) (hr : Good g R s) (i : Fin n) (x : Bits n) :
    err g i (sweep g R i (indices n) x) = false := by
  have hu := sweep_good hg hs hr i (indices n)
  have he := constant (fun y ↦ err g i (sweep g R i (indices n) y))
    (fun a b c ↦ by rw [hu.flat a b c,linear hg])
    (fun j ↦ scanned hg R i _ j (by simp [indices]))
  exact (he x).trans ((he s).symm.trans (by simp [hu.keeps,err,hs]))

theorem invariant (hg : Flat g) (hs : g s = s) (I : List (Fin n)) :
    Good g (reduce g I) s ∧ ∀ i ∈ I, ∀ x, err g i (reduce g I x) = false := by
  induction I with
  | nil => exact ⟨initial g s,by simp⟩
  | cons i I ih =>
    refine ⟨sweep_good hg hs ih.1 i _,?_⟩
    intro j hj x
    rcases List.mem_cons.mp hj with rfl | h
    · exact row hg hs ih.1 _ x
    exact sweep_preserves hg _ _ (ih.2 j h) _ x

theorem fixed (hg : Flat g) (hs : g s = s) (a : Bits n) :
    g (solve g a) = solve g a := by
  funext i
  exact cancel ((invariant hg hs (indices n)).2 i (by simp [indices]) a)

theorem unique (hg : Flat g) (hs : g s = s) (hu : ∀ a, g a = a → a = s) (a : Bits n) :
    solve g a = s := hu _ (fixed hg hs a)

def roots (g : Map n) := Finset.univ.filter fun a ↦ g a = a

def exchange (s t : Bits n) : Equiv (Bits n) (Bits n) :=
  let f := fun x ↦ mix x s t
  have hi : Function.Involutive f := by
    intro x
    funext i
    simp [f,mix,Bool.xor_left_comm,Bool.xor_comm]
  ⟨f,f,hi,hi⟩

open scoped BigOperators

noncomputable def chance (g : Map n) (s : Bits n) : ℝ :=
  𝔼 a, if solve g a = s then 1 else 0

theorem equal (hg : Flat g) (hs : g s = s) {t : Bits n} (ht : g t = t) :
    chance g s = chance g t := by
  refine Fintype.expect_equiv (exchange s t) _ _ fun a ↦ ?_
  apply if_congr _ rfl rfl
  change solve g a = s ↔ solve g (mix a s t) = t
  have h : Stable g (solve g) := (invariant hg hs (indices n)).1.stable
  rw [h s t hs ht]
  constructor
  · intro he; rw [he]; funext i; simp [mix]
  intro he
  funext i
  have hh := congrFun he i
  simp only [mix] at hh
  cases ha : solve g a i <;> cases hb : s i <;> cases hc : t i <;> simp_all

theorem uniform (hg : Flat g) (hs : g s = s) :
    (roots g).card * chance g s = 1 := by
  calc
    _ = ∑ t ∈ roots g, chance g s := by simp
    _ = ∑ t ∈ roots g, chance g t := Finset.sum_congr rfl fun t ht ↦
      equal hg hs (Finset.mem_filter.mp ht).2
    _ = _ := by
      unfold chance
      rw [← Finset.expect_sum_comm]
      have hm (a : Bits n) : solve g a ∈ roots g :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,fixed hg hs a⟩
      simp [hm]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Eliminate
