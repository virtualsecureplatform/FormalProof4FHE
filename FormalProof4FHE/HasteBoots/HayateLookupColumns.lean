module
public import FormalProof4FHE.HasteBoots.HayateLookupRoutes

@[expose] public section
/-!
# Compiling direct and affine requests to registry columns

Every term keeps its coefficient, slot and list position. This also
covers scalars and repeated terms without a distinctness condition.
-/
namespace FormalProof4FHE.HasteBoots.HayateLookupColumns

open HayateGoldSix (K)
open HayateBundles (Tuple)
open HayateRegistry (Column)
open HayateStack (Layout)
open HayateLookupRoutes (Routes)
open HayateLookupRequests (Spec Affine Sources)
open scoped Classical
noncomputable section

variable {r s g : ℕ} (p : Routes s g r)

def direct (i : Fin s) : Column g := ⟨0,1,fun _ => 1,fun _ => p.route i⟩

def linear (a : Affine s) : Column g :=
  ⟨HayateLookupTables.cast a.constant,a.terms.length,
    fun i => HayateLookupTables.cast (a.terms.get i).1,fun i => p.route (a.terms.get i).2⟩

def column (t : Spec s) (i : Fin (t.table.degree+1)) : Column g :=
  match t.linear with
  | none => direct p (t.slots i)
  | some a => linear p a

theorem row_sum {A : Type} (l : List A) (f : A → K) :
    ∑ i : Fin l.length, f (l.get i) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    change ∑ i : Fin (l.length+1), f ((a :: l).get i) = _
    rw [Fin.sum_univ_succ,List.map_cons,List.sum_cons]
    exact congrArg (f a + ·) ih

variable (d : ℕ) (l : Layout) (u : Tuple r)

theorem direct_row (i : Fin s) : (direct p i).row d l (p.rows d u) = p.sources d l i u := by
  funext z
  change 0 + ∑ _ : Fin 1, (1 : K) * p.sources d l i u z = _
  rw [Fin.sum_univ_one,one_mul,zero_add]

theorem linear_row (a : Affine s) :
    (linear p a).row d l (p.rows d u) = a.value (p.sources d l) u := by
  funext z
  exact congrArg (HayateLookupTables.cast a.constant + ·) (row_sum a.terms
    (fun t => HayateLookupTables.cast t.1 * p.sources d l t.2 u z))

theorem column_row (t : Spec s) (i : Fin (t.table.degree+1)) :
    (column p t i).row d l (p.rows d u) = (t.request (p.sources d l)).source u i := by
  simp only [column,Spec.request]
  cases t.linear
  · exact direct_row p d l u _
  · exact linear_row p d l u _

end
end FormalProof4FHE.HasteBoots.HayateLookupColumns
