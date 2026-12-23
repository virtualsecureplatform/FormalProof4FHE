import FormalProof4FHE.LWE.GSWOneCircularStoredParityFeedbackParityBound

/-! # Binary degree under affine substitution and Boolean products -/

open scoped Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Degree
open Prediction (Bits)
open Eliminate
open Eliminate.ParitySpace (plus)

variable {n : ℕ} {d e : ℕ} {f g : Bits n → Bool}

theorem add (hf : Low d f) (hg : Low d g) : Low d (fun x ↦ f x ^^ g x) := by
  induction d generalizing f g with
  | zero =>
    intro x y
    simp only [hf x y,hg x y]
  | succ d ih =>
    intro i
    have he : diff (fun x ↦ f x ^^ g x) i = (fun x ↦ diff f i x ^^ diff g i x) := by
      funext x
      simp [diff,Bool.xor_left_comm,Bool.xor_comm]
    rw [he]
    exact ih (hf i) (hg i)

theorem shift (hf : Low d f) (v : Bits n) : Low d (fun x ↦ f (plus x v)) := by
  induction d generalizing f with
  | zero => exact fun _ _ ↦ hf _ _
  | succ d ih =>
    intro i
    have he : diff (fun x ↦ f (plus x v)) i = fun x ↦ diff f i (plus x v) := by
      funext x
      have h : plus (flip i x) v = flip i (plus x v) := by
        funext j
        by_cases hj : j = i <;> simp [plus,mix,Eliminate.origin,flip,hj]
      simp [diff,h]
    rw [he]
    exact ih (hf i)

theorem unit_flip (x : Bits n) (i : Fin n) : plus x (unit i) = flip i x := by
  funext j
  by_cases hj : j = i <;> simp [plus,mix,Eliminate.origin,flip,unit,hj]

theorem direction (hf : Low (d+1) f) (v : Bits n) :
    Low d (fun x ↦ f x ^^ f (plus x v)) := by
  let mask := fun I : Finset (Fin n) ↦ fun i ↦ if i ∈ I then v i else false
  suffices ∀ I, Low d (fun x ↦ f x ^^ f (plus x (mask I))) by
    simpa [mask] using this Finset.univ
  intro I
  induction I using Finset.induction_on with
  | empty => simpa [mask,show (fun _ : Fin n ↦ false) = Eliminate.origin n from rfl] using
      (constant (n := n) d false)
  | @insert i I hi ih =>
    cases hv : v i
    · have he : mask (insert i I) = mask I := by
        funext j
        by_cases hj : j = i <;> simp [mask,hv,hi,hj]
      rwa [he]
    have he : mask (insert i I) = plus (mask I) (unit i) := by
      funext j
      by_cases hj : j = i <;> simp [mask,hv,hi,hj,plus,mix,Eliminate.origin,unit]
    have h := add ih (shift (hf i) (mask I))
    simp only [he,← ParitySpace.assoc]
    simp only [unit_flip]
    simpa [diff,Bool.xor_assoc] using h

theorem affine (hf : Low d f) {A : Map n} (ha : Flat A) :
    Low d (fun x ↦ f (A x)) := by
  induction d generalizing f with
  | zero => exact fun _ _ ↦ hf _ _
  | succ d ih =>
    intro i
    let v := plus (A (unit i)) (A (Eliminate.origin n))
    have he : diff (fun x ↦ f (A x)) i = (fun x ↦ f (A x) ^^ f (plus (A x) v)) := by
      funext x
      have h : A (flip i x) = plus (A x) v := by
        rw [← unit_flip,plus,ha _ _ _]
        funext j
        simp [plus,mix,Eliminate.origin,v]
      simp [diff,h]
    rw [he]
    exact ih (direction hf v)

theorem product (hf : Low d f) (hg : Low e g) : Low (d+e) (fun x ↦ f x && g x) := by
  induction d generalizing f e g with
  | zero =>
    rw [zero_add]
    have h : f = fun _ ↦ f (Eliminate.origin n) := funext fun x ↦ hf x _
    rw [h]
    cases f (Eliminate.origin n) <;> simp [constant,hg]
  | succ d ih =>
    induction e generalizing f g with
    | zero =>
      rw [Nat.add_zero]
      have h : g = fun _ ↦ g (Eliminate.origin n) := funext fun x ↦ hg x _
      rw [h]
      cases g (Eliminate.origin n) <;> simp [constant,hf]
    | succ e jh =>
      rw [Nat.add_succ]
      intro i
      have he : diff (fun x ↦ f x && g x) i =
          fun x ↦ (diff f i x && g x) ^^ (f (plus x (unit i)) && diff g i x) := by
        have h (a b c r : Bool) : ((a && c) ^^ (b && r)) =
            (((a ^^ b) && c) ^^ (b && (c ^^ r))) := by decide +revert
        funext x
        rw [unit_flip]
        exact h _ _ _ _
      rw [he]
      apply add
      · rw [Nat.succ_add,← Nat.add_succ]
        exact ih (hf i) hg
      · exact jh (shift hf (unit i)) (hg i)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Degree
