module
public import FormalProof4FHE.TFHE.PBSHarmonicBox
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Harmonic
open Triple.Dormant Transcript
variable {n : ℕ}
open scoped Classical

variable (s : Setup stock) (x : Errors stock) (i : RoundIdx)
variable (cs : Log n Cipher) (u : Fin n → Vector) (y : Log n ColumnLaw.Cell)

def requests (d : Direction) : Tuple n := fun j => coeff (cs j) d

def shift : Tuple n := fun j => mask s x (cs j) 0 i

def target (j : Fin n) (a : Z) := ColumnLaw.see s x i (cs j,u j) a = y j

theorem add_requests (d e : Direction) :
    requests cs (d+e) = requests cs d + requests cs e := by
  have h : d+e = adjust d e 1 := by
    funext j r l
    change d j r l + e j r l = d j r l + 1 * e j r l
    rw [one_mul]
  funext j
  simp only [requests,h,linear,one_mul,Pi.add_apply]

theorem shared (d : Direction) :
    (flag (ColumnLaw.meets s x i cs u y (fun j => ColumnLaw.answer s x i (cs j) d)) : ℂ) =
    box (target s x i cs u y) (shift s x i cs + requests cs d) := rfl

/-- Exact discrepancy for one prescribed chronological record. The
nonzero frequencies encode dependencies of the actual signed requests. -/
theorem contrast :
    (Offset.contrast s x i cs u y : ℂ) =
      ∑ k ∈ residual (requests cs), mode (target s x i cs u y) k (shift s x i cs) := by
  rw [Offset.contrast,Complex.ofReal_sub,Complex.ofReal_expect,Complex.ofReal_expect]
  simp only [shared]
  have h := gap (requests cs) (shift s x i cs) (box (target s x i cs u y)) (add_requests cs)
  simp only [product] at h
  exact h

theorem exact_of_free (h : Function.Surjective (requests cs)) :
    Offset.contrast s x i cs u y = 0 := by
  have he : residual (requests cs) = ∅ := by
    ext k
    simp only [Finset.notMem_empty,iff_false,mem]
    rintro ⟨hk,hk'⟩
    exact hk ((separates _).mp (fun v => by
      obtain ⟨z,rfl⟩ := h v
      rw [swap,hk']))
  apply Complex.ofReal_injective
  rw [contrast,he,Finset.sum_empty,Complex.ofReal_zero]
end Circuit.Harmonic
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
