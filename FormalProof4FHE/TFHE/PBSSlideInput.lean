module
public import FormalProof4FHE.TFHE.PBSSlideStep
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Slide
open Double Triple.Dormant Fiber

variable {n : ℕ}
def sourceAt (n : ℕ) : List Op → ℕ → Option (Fin (n+1))
  | [], j => some (Fin.ofNat (n+1) j)
  | _::_,0 => none
  | _::os,j+1 => sourceAt n os j

def untouched (a : Fin (n+1)) : List Op → Prop
  | [] => True
  | o::os => sourceAt n os o.1 ≠ some a ∧ sourceAt n os o.2 ≠ some a ∧ untouched a os

instance untouchedDec (a : Fin (n+1)) (os : List Op) : Decidable (untouched a os) := by
  induction os with
  | nil => exact isTrue trivial
  | cons o os ih =>
    rw [untouched]
    exact instDecidableAnd

def firstRead (n : ℕ) (os : List Op) (o : Op) :=
  ∃ a : Fin (n+1), untouched a os ∧ (sourceAt n os o.1 = some a ∨ sourceAt n os o.2 = some a)

instance firstReadDec (n : ℕ) (os : List Op) (o : Op) : Decidable (firstRead n os o) := by
  unfold firstRead
  infer_instance

abbrev Field := Suffix → Fiber.Test
def shiftBy (a : Fin (n+1)) (d : ℕ) (u : Field) : MasksIn (n+1) :=
  fun b => (0, if b = a then (fun i =>
    ⟨d * (u i).val % 4294967296,by omega⟩) else 0)

variable (b : Fin (n+1) → Bool) (k : Secret) (t : Twiddles) (w : Sample)
  (e : Fin (n+1) → Word) (a : Fin (n+1)) (d : ℕ) (u : Field) (m : MasksIn (n+1))

theorem other (os : List Op) (ha : untouched a os) (j : ℕ) (hj : sourceAt n os j ≠ some a) :
    wires (secret k) t (Circuit.inputs b k ((m + shiftBy a d u),e)) os w j = wires (secret k) t (Circuit.inputs b k (m,e)) os w j := by
  induction os generalizing j with
  | nil =>
    have he : Fin.ofNat (n+1) j ≠ a := fun h => hj (congrArg some h)
    have h : (m+shiftBy a d u) (Fin.ofNat (n+1) j) = m (Fin.ofNat (n+1) j) := by
      simp only [Pi.add_apply,shiftBy,he,↓reduceIte]; exact add_zero _
    change Circuit.inputs b k (m+shiftBy a d u,e) j = Circuit.inputs b k (m,e) j
    simp only [Circuit.inputs,h]
  | cons o os ih =>
    cases j with
    | succ j => exact ih ha.2.2 j hj
    | zero =>
      change nand (withRing (secret k) w.1) w.2.1 t w.2.2 (wires (secret k) t (Circuit.inputs b k ((m + shiftBy a d u),e)) os w o.1)
        (wires (secret k) t (Circuit.inputs b k ((m + shiftBy a d u),e)) os w o.2) = _
      rw [ih ha.2.2 _ ha.1,ih ha.2.2 _ ha.2.1]
      rfl

theorem prior_eq (os : List Op) (ha : untouched a os) :
    prior (secret k) t (Circuit.inputs b k ((m + shiftBy a d u),e)) w os = prior (secret k) t (Circuit.inputs b k (m,e)) w os := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    rw [prior,prior,ih ha.2.2,request,request,
      other b k t w e a d u m os ha.2.2 _ ha.1,other b k t w e a d u m os ha.2.2 _ ha.2.1]

theorem primary (os : List Op) (j : ℕ) (hj : sourceAt n os j = some a) :
    wires (secret k) t (Circuit.inputs b k (m,e)) os w j = Layer.leaf (secret k) b e a m := by
  induction os generalizing j with
  | nil =>
    have h : Fin.ofNat (n+1) j = a := Option.some.inj hj
    subst a
    rfl
  | cons o os ih =>
    cases j with
    | succ j => exact ih j hj
    | zero => contradiction

end Circuit.Slide
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
