module
public import FormalProof4FHE.HasteBoots.HayateAffine

@[expose] public section
/-!
# Compiling a lane-ordered affine table into a packed source

At width eight the low three bits select a lane. The remaining
bits index the Boolean cube in the order used by the matrix fold.
Compilation records the offset and one column for each input.
The readback theorem substitutes any pinned public rows.
-/
namespace FormalProof4FHE.HasteBoots.HayatePackedSource

open HayateRadix (F)
open HayateAffine (Expr Public literal variableAt physical source transform Poly)
open HayateTransform (Index)
open HayateMatrix (Source)
open MatrixFold (Cube)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

variable {r d n : ℕ} (pub : Public r)

def replace : Expr r d →ₗ[F] Expr r d where
  toFun f := literal (f none) + ∑ i, ∑ l, f (some (i,l)) • physical pub i l
  map_add' := by
    intro a b
    have h : literal (r := r) (d := d) (a none + b none) =
        literal (a none) + literal (b none) := by
      funext x
      cases x <;> simp [literal]
    simp only [Pi.add_apply,h,add_smul,Finset.sum_add_distrib]
    abel
  map_smul' := by
    intro c b
    have h : literal (r := r) (d := d) (c * b none) = c • literal (b none) := by
      funext x
      cases x <;> simp [literal]
    simp only [Pi.smul_apply,h,RingHom.id_apply,smul_add,Finset.smul_sum,smul_eq_mul,mul_smul]

@[simp] theorem read (i : Fin r) (l : Fin (2^d)) :
    replace pub (variableAt i l) = physical pub i l := by
  have z : (literal 0 : Expr r d) = 0 := by funext x; simp [literal]
  simp [replace,variableAt,ite_and,ite_smul,z]

@[simp] theorem const (x : F) : replace pub (literal x : Expr r d) = literal x := by
  simp [replace,literal]

theorem private_row (i : Fin r) (l : Fin (2^d)) (eq : pub i = none) :
    replace pub (variableAt i l) = variableAt i l := by
  rw [read,physical,eq]

theorem public_row (i : Fin r) (l : Fin (2^d)) {a : ℕ → F} (eq : pub i = some a) :
    replace pub (variableAt i l) = literal (a l.val) := by
  rw [read,physical,eq]

theorem ntt (a : Poly r d) (j : Index) :
    replace pub (transform a j) = transform (fun i => replace pub (a i)) j := by
  simp only [transform,map_sum,map_smul]

def position (c : Cube n) (l : Fin 8) : Fin (2^(n+3)) :=
  ⟨8*(FlatMatrixFold.index n c).val+l.val,by
    have := (FlatMatrixFold.index n c).isLt
    rw [pow_add]
    omega⟩

theorem covers (i : Fin (2^(n+3))) : ∃ (c : Cube n) (l : Fin 8), position c l = i := by
  have h : i.val < 2^n*8 := lt_of_lt_of_eq i.isLt (pow_add _ _ _)
  let j : Fin (2^n) := ⟨i.val/8,by omega⟩
  refine ⟨(FlatMatrixFold.index n).symm j,⟨i.val%8,by omega⟩,Fin.ext ?_⟩
  simp only [position,Equiv.apply_symm_apply,j]
  omega

theorem unique (c c' : Cube n) (l l' : Fin 8) (h : position c l = position c' l') :
    c = c' ∧ l = l' := by
  have eq := congrArg Fin.val h
  simp only [position] at eq
  exact ⟨(FlatMatrixFold.index n).injective (Fin.ext (by omega)),Fin.ext (by omega)⟩

abbrev Cells (r d n : ℕ) := Fin (2^(n+3)) → Expr r d

def compile (f : Cells r d n) : Source r d n where
  offset c l := f (position c l) none
  column i j c l := f (position c l) (some (i,j))

theorem compiled (f : Cells r d n) (c : Cube n) (l : Fin 8) :
    source pub (compile f) c l = replace pub (f (position c l)) := rfl

theorem residual (f : Cells r d n) (i : Fin (2^(n+3))) (x y : Expr r d)
    (h : replace pub (f i) = x-y) : HayateAffine.zero pub (compile f) x y := by
  obtain ⟨c,l,rfl⟩ := covers (n := n) i
  exact ⟨c,l,h⟩

end
end FormalProof4FHE.HasteBoots.HayatePackedSource
