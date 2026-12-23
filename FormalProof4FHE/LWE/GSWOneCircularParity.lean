import FormalProof4FHE.LWE.GSWOneCircularPrefixFamily

/-! # A half-dimensional LWE embedding preserving one binary parity per pair -/

open Matrix OracleComp
open scoped FormalProof4FHE

namespace FormalProof4FHE.LWE.GSWOneCircular.Parity
open GSWSelfKey Restriction Prediction MultiKeyAffine

variable {q d n m : ℕ} [NeZero q]

def left (u v a b : Bool) := if u then maskedBit (v && a) b else a
def right (u a b : Bool) := if u then a else b

def parity (u v x y : Bool) := xor (u && x) (v && y)

theorem project (u v a b : Bool) :
    parity u v (left u v a b) (right u a b) = ((u || v) && b) := by
  cases u <;> cases v <;> cases a <;> cases b <;> rfl

variable (e : Fin d ⊕ Fin d ≃ Fin n) (u v : Bits d)

def keyPerm : Bits d × Bits d ≃ Bits d × Bits d where
  toFun x := (fun i ↦ left (u i) (v i) (x.1 i) (x.2 i),
    fun i ↦ right (u i) (x.1 i) (x.2 i))
  invFun x := (fun i ↦ right (u i) (x.2 i) (x.1 i),
    fun i ↦ if u i then maskedBit (v i && x.2 i) (x.1 i) else x.2 i)
  left_inv x := by
    apply Prod.ext <;> funext i <;> cases hu : u i <;> simp [hu, left, right]
  right_inv x := by
    apply Prod.ext <;> funext i <;> cases hu : u i <;> simp [hu, left, right]

def keys : Bits d × Bits d ≃ Bits n := (keyPerm u v).trans (join e Bool)

def sketch (s : Bits n) : Bits d :=
  fun i ↦ parity (u i) (v i) (s (e (.inl i))) (s (e (.inr i)))

def publicBits (b : Bits d) : Bits d := fun i ↦ ((u i || v i) && b i)

theorem sketch_eq (a b : Bits d) :
    sketch e u v (keys e u v (a,b)) = publicBits u v b := by
  funext i
  simpa [sketch, keys, keyPerm, join, publicBits] using project (u i) (v i) (a i) (b i)

variable (b : Bits d)

def offset (i : Fin d) (z : ZMod q) :=
  if v i then maskSign (b i) * z else 0

def shear : Masks q d m × Masks q d m ≃ Masks q d m × Masks q d m where
  toFun x := (fun i j ↦ if u i then x.2 i j else x.1 i j,
    fun i j ↦ if u i then x.1 i j - offset v b i (x.2 i j) else x.2 i j)
  invFun x := (fun i j ↦ if u i then x.2 i j + offset v b i (x.1 i j) else x.1 i j,
    fun i j ↦ if u i then x.1 i j else x.2 i j)
  left_inv x := by
    apply Prod.ext <;> ext i j <;> cases hu : u i <;> simp [hu]
  right_inv x := by
    apply Prod.ext <;> ext i j <;> cases hu : u i <;> simp [hu]

def maskPerm : Masks q d m × Masks q d m ≃ Masks q n m :=
  (shear u v b).trans (masks e)

omit [NeZero q] in
theorem coordinate (i : Fin d) (a : Bool) (A B : ZMod q) :
    embedBit (left (u i) (v i) a (b i)) * (if u i then B else A) +
      embedBit (right (u i) a (b i)) * (if u i then A - offset v b i B else B) =
      embedBit a * A + embedBit (b i) * B := by
  cases hu : u i <;> cases hv : v i <;> cases hb : b i <;> cases a <;>
    simp [embedBit, left, right, maskedBit, offset, maskSign, hv, hb]
  all_goals ring

omit [NeZero q] in
theorem phase (a : Bits d) (A B : Masks q d m) :
    vecMul (binaryEmbed (keys e u v (a,b))) (maskPerm e u v b (A,B)) =
      vecMul (binaryEmbed a) A + vecMul (binaryEmbed b) B := by
  unfold keys maskPerm
  rw [Equiv.trans_apply, Equiv.trans_apply]
  rw [show keyPerm u v (a,b) = ((keyPerm u v (a,b)).1,(keyPerm u v (a,b)).2) from rfl,
      show shear u v b (A,B) = ((shear u v b (A,B)).1,(shear u v b (A,B)).2) from rfl,
      joined]
  funext j
  simp only [Pi.add_apply, vecMul, dotProduct, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact coordinate u v b i (a i) (A i j) (B i j)

end FormalProof4FHE.LWE.GSWOneCircular.Parity
