module
public import FormalProof4FHE.HasteBoots.HayatePackedSource
public import FormalProof4FHE.HasteBoots.HayateLocations

@[expose] public section
/-!
# Native scalar indices for the packed product checks

The polynomial coefficient varies fastest, then the rotation,
then the ciphertext half. In the batched prefix product the gate
index is outermost. This order is specific to the product checks.
-/
namespace FormalProof4FHE.HasteBoots.HayatePackedOrder

open HayateGate (Padded)
open HayateLocations (side coordinate inner block)
open HayateTransform (Index)
open HayatePackedSource (Cells)
open HayateAffine (Expr)
open scoped Classical
noncomputable section

def small : Bool × Index ≃ Fin (2^11) :=
  (Equiv.prodCongr finTwoEquiv.symm (Equiv.refl Index)).trans finProdFinEquiv

def large : Bool × Padded × Index ≃ Fin (2^21) :=
  (Equiv.prodCongr finTwoEquiv.symm finProdFinEquiv).trans finProdFinEquiv

theorem short (b : Bool) (i : Index) : small (b,i) = coordinate b i := by
  apply Fin.ext
  change i.val + 1024 * (finTwoEquiv.symm b).val = 1024 * side b + i.val
  rw [add_comm]
  cases b <;> rfl

theorem long (b : Bool) (j : Padded) (i : Index) :
    (large (b,j,i)).val = 1024*(1024*side b+j.val)+i.val := by
  change i.val + 1024*j.val + 1048576*(finTwoEquiv.symm b).val = _
  rw [show (finTwoEquiv.symm b).val = side b by cases b <;> rfl]
  omega

theorem chunks (b : Bool) (j : Padded) (i : Index) :
    (large (b,j,i)).val = 2^18*(block b j).val+(inner j i).val :=
  (long b j i).trans (HayateLocations.unpack b j i)

def stack (e : ℕ) : Fin (2^e) × Bool × Padded × Index ≃ Fin (2^(17+e+1+3)) :=
  ((Equiv.prodCongr (Equiv.refl _) large).trans finProdFinEquiv).trans
    (finCongr (show 2^e*2^21 = 2^(17+e+1+3) by rw [← pow_add]; congr 1; omega))

theorem stacked (e : ℕ) (g : Fin (2^e)) (b : Bool) (j : Padded) (i : Index) :
    (stack e (g,b,j,i)).val = 2^21*g.val + 1024*(1024*side b+j.val)+i.val := by
  change (large (b,j,i)).val+2^21*g.val = _
  rw [long]
  omega

variable {r d k e : ℕ}

def halves (f : Bool → Index → Expr r d) : Cells r d 8 :=
  fun a => let x := small.symm a; f x.1 x.2

def rounds (f : Bool → Padded → Index → Expr r d) : Cells r d 18 :=
  fun a => let x := large.symm a; f x.1 x.2.1 x.2.2

def gates (e : ℕ) (f : Fin k → Bool → Padded → Index → Expr r d) :
    Cells r d (17+e+1) := fun a =>
  let x := (stack e).symm a
  if h : x.1.val < k then f ⟨x.1.val,h⟩ x.2.1 x.2.2.1 x.2.2.2 else 0

@[simp] theorem half (f : Bool → Index → Expr r d) (b : Bool) (i : Index) :
    halves f (small (b,i)) = f b i := by simp only [halves,Equiv.symm_apply_apply]

@[simp] theorem row (f : Bool → Padded → Index → Expr r d) (b : Bool) (j : Padded) (i : Index) :
    rounds f (large (b,j,i)) = f b j i := by simp only [rounds,Equiv.symm_apply_apply]

@[simp] theorem gate (f : Fin k → Bool → Padded → Index → Expr r d) (size : k ≤ 2^e)
    (g : Fin k) (b : Bool) (j : Padded) (i : Index) :
    gates e f (stack e (g.castLE size,b,j,i)) = f g b j i := by
  simp only [gates,Equiv.symm_apply_apply,Fin.val_castLE,g.isLt,↓reduceDIte,Fin.eta]

theorem padded (f : Fin k → Bool → Padded → Index → Expr r d)
    (g : Fin (2^e)) (h : k ≤ g.val) (b : Bool) (j : Padded) (i : Index) :
    gates e f (stack e (g,b,j,i)) = 0 := by
  simp only [gates,Equiv.symm_apply_apply,dite_eq_right (Nat.not_lt.mpr h)]

end
end FormalProof4FHE.HasteBoots.HayatePackedOrder
