module
public import FormalProof4FHE.HasteBoots.HayateNative
public import FormalProof4FHE.HasteBoots.HayateComparison
public import FormalProof4FHE.HasteBoots.NativeNTTRoots

@[expose] public section
/-!
# Scalar equations read from the recovered packed tables

Each projection identifies the individual inputs and the output
of a gate at one packed cell. The equations between them follow
from the recovered checks. Shared-key slots have no gate index.
-/
namespace FormalProof4FHE.HasteBoots.HayateProjection

open HayateRadix (F)
open HayateBundles (Tuple)
open HayateHadamard (Cell Data Factor shape)
open HayateMatrix (Source)
open HayateNative (Product)
open HayateBase (rows)
open MatrixFold (Cube)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {r d n t k : ℕ} {u : Tuple r}

def zero (a : Source r d n) (u : Tuple r) := a.table (rows d u) = 0

def atZero (a : Source r d n) (u : Tuple r) (x y : F) :=
  ∃ c l, a.table (rows d u) c l = x - y

theorem atZero.equal {a : Source r d n} {x y : F} (h : atZero a u x y)
    (ok : zero a u) : x = y := by
  obtain ⟨c,l,hc⟩ := h
  exact sub_eq_zero.mp (hc.symm.trans (congrFun (congrFun ok c) l))

def factors (a : Product r d n) (u : Tuple r) := fun i => (a.tables i).table (rows d u)

def good (a : Product r d n) (u : Tuple r) := HayateZero.holds (shape 1) (factors a u)

def atProduct (a : Product r d n) (u : Tuple r) (x y z : F) :=
  ∃ c l, factors a u (.inl (some 0)) c l = x ∧ factors a u (.inr 0) c l = y ∧
    factors a u (.inl none) c l = z

theorem atProduct.mul {a : Product r d n} {x y z : F} (h : atProduct a u x y z)
    (ok : good a u) : x * y = z := by
  obtain ⟨c,l,hx,hy,hz⟩ := h
  have he := ok c l
  have eq := (HayateHadamard.expression (t := 1) (fun i => factors a u i c l)).symm.trans he
  simp only [Fin.sum_univ_one,hx,hy,hz] at eq
  exact sub_eq_zero.mp eq

def atSum (a : Data r d n t k) (u : Tuple r) (gate : Fin (k+1))
    (x y : Fin t → F) (z : F) :=
  ∃ c l, (∀ i, a.original u (.inl (some i,gate)) c l = x i) ∧
    (∀ i, a.original u (.inr i) c l = y i) ∧ a.original u (.inl (none,gate)) c l = z

theorem atSum.sum {a : Data r d n t k} {gate : Fin (k+1)} {x y : Fin t → F} {z : F}
    (h : atSum a u gate x y z) (ok : a.valid u) : z = ∑ j, x j * y j := by
  obtain ⟨c,l,hx,hy,hz⟩ := h
  simpa only [hx,hy,hz] using (ok gate c l).symm

def halves : Bool × Fin 8 ≃ Fin 16 :=
  (Equiv.prodCongr finTwoEquiv.symm (Equiv.refl (Fin 8))).trans finProdFinEquiv

theorem halves_order (j : Fin 8) :
    (halves (false,j)).val = j.val ∧ (halves (true,j)).val = 8+j.val := by
  revert j
  decide

def atDouble (a : Data r d n 16 k) (u : Tuple r) (gate : Fin (k+1))
    (x y : Bool → Fin 8 → F) (z : F) :=
  atSum a u gate (fun i => x (halves.symm i).1 (halves.symm i).2)
    (fun i => y (halves.symm i).1 (halves.symm i).2) z

theorem atDouble.sum {a : Data r d n 16 k} {gate : Fin (k+1)} {x y : Bool → Fin 8 → F}
    {z : F} (h : atDouble a u gate x y z) (ok : a.valid u) :
    z = ∑ b, ∑ j, x b j * y b j := by
  rw [atSum.sum h ok,← halves.sum_comp,Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply]

end
end FormalProof4FHE.HasteBoots.HayateProjection
