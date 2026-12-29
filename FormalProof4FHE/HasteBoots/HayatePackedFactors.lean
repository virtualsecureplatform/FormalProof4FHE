module
public import FormalProof4FHE.HasteBoots.HayatePackedSource

@[expose] public section
/-!
# Packed factors and their common cell

A shared product sum has one vector of right factors and different
left factors and targets per gate. For a single multiplication the
first two factors are the inputs and the third is the target.
-/
namespace FormalProof4FHE.HasteBoots.HayatePackedFactors

open HayateAffine (Expr Public)
open HayatePackedSource (Cells compile covers replace)
open HayateHadamard (Data Factor)
open HayateNative (Product)
open HayateMatrix (Source)
noncomputable section

variable {r d t n k : ℕ}

def sum (size : k+1 ≤ 1024) (x : Fin (k+1) → Fin t → Cells r d (n+1))
    (y : Fin t → Cells r d (n+1)) (z : Fin (k+1) → Cells r d (n+1)) :
    Data r d n t k where
  bound := size
  tables
    | .inl (some j,g) => compile (x g j)
    | .inl (none,g) => compile (z g)
    | .inr j => compile (y j)

def product (x y z : Cells r d (n+1)) : Factor 1 → Source r d (n+1)
  | .inl (some _) => compile x
  | .inr _ => compile y
  | .inl none => compile z

theorem shared (pub : Public r) (size : k+1 ≤ 1024)
    (x : Fin (k+1) → Fin t → Cells r d (n+1)) (y : Fin t → Cells r d (n+1))
    (z : Fin (k+1) → Cells r d (n+1)) (g : Fin (k+1)) (i : Fin (2^(n+1+3)))
    {X Y : Fin t → Expr r d} {Z : Expr r d}
    (left : ∀ j, replace pub (x g j i) = X j)
    (right : ∀ j, replace pub (y j i) = Y j)
    (target : replace pub (z g i) = Z) :
    HayateAffine.sum pub (sum size x y z) g X Y Z := by
  obtain ⟨c,l,rfl⟩ := covers (n := n+1) i
  exact ⟨c,l,left,right,target⟩

theorem single (pub : Public r) (a : Product r d n) (x y z : Cells r d (n+1))
    (eq : a.tables = product x y z) (i : Fin (2^(n+1+3))) {X Y Z : Expr r d}
    (left : replace pub (x i) = X) (right : replace pub (y i) = Y)
    (target : replace pub (z i) = Z) :
    HayateAffine.product pub a X Y Z := by
  obtain ⟨c,l,rfl⟩ := covers (n := n+1) i
  unfold HayateAffine.product
  rw [eq]
  exact ⟨c,l,left,right,target⟩

end
end FormalProof4FHE.HasteBoots.HayatePackedFactors
