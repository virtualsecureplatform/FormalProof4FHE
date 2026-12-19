module
public import FormalProof4FHE.TFHE.PBSSlideOrder
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Slide
open Double Triple.Dormant Fiber

def matchesAt (xs ys : List Op) (i : ℕ) :=
  (∀ (f : ℕ → Cipher) j, tree f ys (liftIndex i j) = tree f xs j) ∧
  (∀ (s : Setup stock) (t : Twiddles) (f : ℕ → Cipher) (w : Sample),
    (prior s t f w xs).Perm (prior s t f w ys))

theorem request_eq {xs ys : List Op} {i : ℕ} (h : matchesAt xs ys i)
    (s : Setup stock) (t : Twiddles) (f : ℕ → Cipher) (w : Sample) (o : Op) :
    request s t f w ys (relocate i o) = request s t f w xs o := by
  rw [← query_eq,← query_eq,relocate,h.1,h.1]

theorem next (o p : Op) (xs ys : List Op) (i : ℕ) (hx : o.1 ≠ i) (hy : o.2 ≠ i)
    (h : matchesAt xs (p::ys) i) :
    matchesAt (o::xs) (bump p::(skip i o.1,skip i o.2)::ys) (i+1) := by
  let q : Op := (skip i o.1,skip i o.2)
  have he : relocate i o = bump q := by rw [relocate,lift_other _ _ hx,lift_other _ _ hy];rfl
  constructor
  · intro f j
    cases j with
    | zero =>
      have hl := h.1 f o.1
      have hr := h.1 f o.2
      rw [lift_other _ _ hx] at hl
      rw [lift_other _ _ hy] at hr
      change Tree.gate (tree f ys (skip i o.1)) (tree f ys (skip i o.2)) =
        Tree.gate (tree f xs o.1) (tree f xs o.2)
      rw [←hl,←hr];rfl
    | succ j =>
      rw [lift_succ,← show tree f xs j = tree f (o::xs) (j+1) from rfl,←h.1]
      split
      · subst j
        simp only [liftIndex,↓reduceIte]
        rfl
      next hn => rw [lift_other i j hn]; rfl
  intro s t f w
  have ht := request_eq h s t f w o
  rw [he] at ht
  change request s t f w ys q = request s t f w xs o at ht
  rw [prior,←ht]
  exact (List.Perm.cons _ (h.2 s t f w)).trans (List.Perm.swap _ _ _)

theorem pull (xs : List Op) (i : ℕ) (h : ready xs i) :
    ∃ p ys, matchesAt xs (p::ys) i ∧ ys.length+1 = xs.length := by
  induction xs generalizing i with
  | nil => exact False.elim h
  | cons o xs ih =>
    cases i with
    | zero =>
      refine ⟨o,xs,⟨?_,fun _ _ _ _ => List.Perm.refl _⟩,rfl⟩
      intro f j
      rw [show liftIndex 0 j = j by simp only [liftIndex,skip];split_ifs <;> omega]
    | succ i =>
      obtain ⟨hx,hy,hr⟩ := h
      obtain ⟨p,ys,hm,hl⟩ := ih i hr
      exact ⟨_,_,next o p xs ys i hx hy hm,by simp only [List.length_cons,hl]⟩

end Circuit.Slide
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
