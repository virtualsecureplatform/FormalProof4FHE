import FormalProof4FHE.LWE.GSWOneCircularSecurity

/-! # Restricting the quadratic signal to a block of hidden bits

The reduction draws the complementary bits once for the entire stored
view. A translation of the complete mask absorbs every term involving
one known bit. Only the quadratic terms internal to the block remain. -/

open Matrix OracleComp
open scoped FormalProof4FHE

namespace FormalProof4FHE.LWE.GSWOneCircular.Restriction
open GSWSelfKey GSWSampling GSWQuadraticPreimageGSW

variable {q d l n m : ℕ} [NeZero q] (e : Fin d ⊕ Fin l ≃ Fin n)

def join (α : Type) : (Fin d → α) × (Fin l → α) ≃ (Fin n → α) where
  toFun x i := Sum.elim x.1 x.2 (e.symm i)
  invFun z := (fun i ↦ z (e (.inl i)), fun i ↦ z (e (.inr i)))
  left_inv x := by simp
  right_inv z := by
    funext i
    obtain ⟨a, rfl⟩ := e.surjective i
    cases a <;> simp

abbrev Masks (q n m : ℕ) := Matrix (Fin n) (Fin m) (ZMod q)

def masks : Masks q d m × Masks q l m ≃ Masks q n m :=
  join e (Fin m → ZMod q)

omit [NeZero q] in
theorem joined (a : Fin d → Bool) (b : Fin l → Bool) (A : Masks q d m) (B : Masks q l m) :
    vecMul (binaryEmbed (join e Bool (a,b))) (masks e (A,B)) =
      vecMul (binaryEmbed a) A + vecMul (binaryEmbed b) B := by
  funext j
  unfold vecMul dotProduct
  rw [← e.sum_comp, Fintype.sum_sum_type]
  have ha (i : Fin d) : masks e (A,B) (e (.inl i)) = A i := by
    change join e _ (A,B) _ = _
    simp [join]
    rfl
  have hb (i : Fin l) : masks e (A,B) (e (.inr i)) = B i := by
    change join e _ (A,B) _ = _
    simp [join]
    rfl
  simp [binaryEmbed, ha, hb, join]

def hidden (a : Fin d → Bool) : Fin n → ZMod q := join e _ (binaryEmbed a, 0)
def known (b : Fin l → Bool) : Fin n → ZMod q := join e _ (0, binaryEmbed b)

omit [NeZero q] in
theorem split (a : Fin d → Bool) (b : Fin l → Bool) :
    (binaryEmbed (join e Bool (a,b)) : Fin n → ZMod q) = hidden e a + known e b := by
  funext i
  obtain ⟨j, rfl⟩ := e.surjective i
  cases j <;> simp [binaryEmbed, hidden, known, join]

variable (g : GSWGadget.Parameters q) (p : ℕ)

def derivative (y : Fin n → ZMod q) : Masks q n (errorCount g n p) :=
  fun i ↦ Fin.addCases (fun _ ↦ 0) fun j ↦
    ((quadratic g n j).mulVec y + vecMul y (quadratic g n j)) i

theorem polar (x y : Fin n → ZMod q) :
    Layout.cross g n p (x + y) = Layout.cross g n p x +
      vecMul (x + y) (derivative g p y) - Layout.cross g n p y := by
  funext j
  rw [Pi.sub_apply, Pi.add_apply]
  refine Fin.addCases (m := p) (n := columns g n) (fun i ↦ ?_) (fun i ↦ ?_) j
  · simp [Layout.cross, vecMul, dotProduct, derivative]
  · simp only [Layout.cross, Fin.addCases_right]
    have hm : vecMul (x+y) (derivative g p y) (Fin.natAdd p i) =
        dotProduct (x+y) ((quadratic g n i).mulVec y + vecMul y (quadratic g n i)) := by
      simp only [vecMul, derivative, Fin.addCases_right]
    rw [hm, mulVec_add]
    simp only [add_dotProduct, dotProduct_add]
    rw [dotProduct_comm x (vecMul _ _), dotProduct_comm y (vecMul _ _),
      ← dotProduct_mulVec, ← dotProduct_mulVec]
    abel

variable (b : Fin l → Bool) (B : Masks q l (errorCount g n p))

def shift : Masks q n (errorCount g n p) :=
  Layout.affine g n p + derivative g p (known e b)

def extend (X : BatchTranscript (ZMod q) d (errorCount g n p)) :
    BatchTranscript (ZMod q) n (errorCount g n p) :=
  (masks e (X.1,B) - shift e g p b,
    X.2 + vecMul (binaryEmbed b) B - Layout.cross g n p (known e b))

theorem extend_eq (a : Fin d → Bool) (A : Masks q d (errorCount g n p))
    (z f : Fin (errorCount g n p) → ZMod q) :
    let s := binaryEmbed (R := ZMod q) (join e Bool (a,b))
    let M := masks e (A,B) - shift e g p b
    extend e g p b B (A, vecMul (binaryEmbed a) A + z + f) =
      (M, vecMul s M + vecMul s (Layout.affine g n p) + Layout.cross g n p s -
        Layout.cross g n p (hidden e a) + z + f) := by
  dsimp only
  unfold extend shift
  rw [vecMul_sub, joined, vecMul_add, split, polar]
  congr 1
  abel_nf
  simp only [add_assoc]

end FormalProof4FHE.LWE.GSWOneCircular.Restriction
