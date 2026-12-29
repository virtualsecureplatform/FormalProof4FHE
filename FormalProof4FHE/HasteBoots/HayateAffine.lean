module
public import FormalProof4FHE.HasteBoots.HayateMapping

@[expose] public section
/-!
# Public coefficient tests for packed verifier tables

Compare an offset and one coefficient for each physical source slot.
For a public row the committed codeword can be used to substitute
known data before comparing. A coefficient equality entails the
corresponding scalar registration simultaneously for every candidate
of the received matrix. The NTT comparison uses the images of the
standard basis, with no assumptions on private polynomials.
-/
namespace FormalProof4FHE.HasteBoots.HayateAffine

open HayateRadix (F)
open HayateBase (rows)
open HayateBundles (Tuple Code Matrix)
open HayateRouting (publicRow pinned)
open HayateMatrix (Source)
open HayateHadamard (Data)
open HayateNative (Product)
open HayateTransform (Word Index ntt)
open MatrixFold (Cube)
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 18000

variable {r d n k t w : ℕ}

abbrev Expr (r d : ℕ) := Option (Fin r × Fin (2^d)) → F
abbrev Public (r : ℕ) := Fin r → Option (ℕ → F)
abbrev Poly (r d : ℕ) := Index → Expr r d

def literal (x : F) : Expr r d := fun j => if j = none then x else 0
def variableAt (i : Fin r) (l : Fin (2^d)) : Expr r d :=
  fun j => if j = some (i,l) then 1 else 0

def eval (d : ℕ) (u : Tuple r) : Expr r d →ₗ[F] F where
  toFun f := f none + ∑ i, ∑ l, rows d u i l.val * f (some (i,l))
  map_add' := by
    intro a b
    simp only [Pi.add_apply,mul_add,sum_add_distrib]
    ring
  map_smul' := by
    intro c b
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_add,mul_sum]
    exact congrArg (_ + ·) (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)

variable (d) (u : Tuple r)

@[simp] theorem const (x : F) : eval d u (literal x) = x := by
  simp [eval,literal]

@[simp] theorem read (i : Fin r) (l : Fin (2^d)) :
    eval d u (variableAt i l) = rows d u i l.val := by
  simp [eval,variableAt,ite_and]

/-- The public template compares entries of the received word,
    without first choosing a list candidate. -/
def pinnedRows (pub : Public r) (c : Code w d) (ys : Matrix w r) :=
  ∀ i x, pub i = some x → publicRow c ys i x

def agrees (pub : Public r) :=
  ∀ i x, pub i = some x → ∀ l : Fin (2^d), rows d u i l.val = x l.val

theorem fromCode {pub : Public r} {c : Code w d} {ys : Matrix w r}
    (fixed : pinnedRows d pub c ys) (mem : u ∈ c.list ys) : agrees d u pub :=
  fun i x eq l => pinned (fixed i x eq) mem _ l.isLt

variable {d} (pub : Public r)

def physical (i : Fin r) (l : Fin (2^d)) : Expr r d :=
  match pub i with
  | none => variableAt i l
  | some x => literal (x l.val)

theorem substitute (ok : agrees d u pub) (i : Fin r) (l : Fin (2^d)) :
    eval d u (physical pub i l) = rows d u i l.val := by
  unfold physical
  split
  · exact read _ _ _ _
  · next x eq => rw [const,ok _ _ eq]

def source (a : Source r d n) (c : Cube n) (l : Fin 8) : Expr r d :=
  literal (a.offset c l) + ∑ i, ∑ h : Fin (2^d), a.column i h c l • physical pub i h

theorem table (ok : agrees d u pub) (a : Source r d n) (c : Cube n) (l : Fin 8) :
    eval d u (source pub a c l) = a.table (rows d u) c l := by
  simp only [source,Source.table,map_add,map_sum,map_smul,const,substitute u pub ok,
    Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]

def transform (a : Poly r d) (i : Index) : Expr r d :=
  ∑ j, ntt (Pi.single j 1) i • a j

theorem basis (a : Word) : ∑ j, a j • (Pi.single j 1 : Word) = a := by
  funext i
  simp [Finset.sum_apply,Pi.single_apply]

@[simp] theorem eval_transform (a : Poly r d) (i : Index) :
    eval d u (transform a i) = ntt (fun j => eval d u (a j)) i := by
  have h := congrArg (fun x => ntt x i) (basis (fun j => eval d u (a j)))
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h
  simpa only [transform,map_sum,map_smul,smul_eq_mul,mul_comm] using h

def zero (src : Source r d n) (x y : Expr r d) :=
  ∃ c l, source pub src c l = x - y

def product (a : Product r d n) (x y z : Expr r d) :=
  ∃ c l, source pub (a.tables (.inl (some 0))) c l = x ∧
    source pub (a.tables (.inr 0)) c l = y ∧ source pub (a.tables (.inl none)) c l = z

def sum (a : Data r d n t k) (gate : Fin (k+1)) (x y : Fin t → Expr r d) (z : Expr r d) :=
  ∃ c l, (∀ j, source pub (a.tables (.inl (some j,gate))) c l = x j) ∧
    (∀ j, source pub (a.tables (.inr j)) c l = y j) ∧
    source pub (a.tables (.inl (none,gate))) c l = z

variable {u pub}

theorem zero.atRow {a : Source r d n} {x y : Expr r d}
    (h : zero pub a x y) (ok : agrees d u pub) :
    HayateProjection.atZero a u (eval d u x) (eval d u y) := by
  obtain ⟨c,l,e⟩ := h
  exact ⟨c,l,by rw [← table u pub ok,e,map_sub]⟩

theorem product.atRow {a : Product r d n} {x y z : Expr r d}
    (h : product pub a x y z) (ok : agrees d u pub) :
    HayateProjection.atProduct a u (eval d u x) (eval d u y) (eval d u z) := by
  obtain ⟨c,l,hx,hy,hz⟩ := h
  refine ⟨c,l,?_⟩
  simp only [HayateProjection.factors,← table u pub ok,hx,hy,hz,and_self]

theorem sum.atRow {a : Data r d n t k} {x y : Fin t → Expr r d} {z : Expr r d}
    {gate : Fin (k+1)} (h : sum pub a gate x y z) (ok : agrees d u pub) :
    HayateProjection.atSum a u gate (fun j => eval d u (x j))
      (fun j => eval d u (y j)) (eval d u z) := by
  obtain ⟨c,l,hx,hy,hz⟩ := h
  refine ⟨c,l,?_⟩
  simp only [Data.original,← table u pub ok,hx,hy,hz,implies_true,and_self]

end
end FormalProof4FHE.HasteBoots.HayateAffine
