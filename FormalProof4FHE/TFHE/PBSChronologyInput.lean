module
public import FormalProof4FHE.TFHE.PBSChronologyTrace
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Chronology
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
variable {n : ℕ} (bits : Fin (n+1) → Bool) (k : Secret) (t : Twiddles)
  (e : Fin (n+1) → Word) (r : RowWords)

theorem invol (i : Suffix) : rearAt (rearAt i) = i := by
  have hi : i.val < 394 := i.isLt
  apply Fin.ext
  simp only [rearAt]
  omega

theorem primary_mask (R : RingTape) (z : Masks n) (j : ℕ) (hj : j < n+1) (i : Suffix) :
    (trace bits k t e r []).get R z j i = (z.1 ⟨j,hj⟩).2 (rearAt i) := by
  have hh : Fin.ofNat (n+1) j = (⟨j,hj⟩ : Fin (n+1)) := Fin.ext (Nat.mod_eq_of_lt hj)
  simp only [trace,wire,List.length_nil,Program.index,hj,↓reduceIte,zero_add,wires,execute,
    Circuit.inputs,hh,Smooth.suffix,encrypt_rear,rightMask]
  apply Fin.ext
  simp only [BitVec.val_toFin]
  norm_num [Int.toNat_emod]

def adjust (a : Fin (n+1)) (x : Space) : Masks n :=
  (fun j => (0, if j = a then fun i => x (rearAt i) else 0),0)

theorem vary (R : RingTape) (z : Masks n) (a : Fin (n+1)) (x : Space) :
    (trace bits k t e r []).get R (z + adjust a x) a.val =
      (trace bits k t e r []).get R z a.val + x := by
  funext i
  rw [Pi.add_apply,primary_mask _ _ _ _ _ _ _ _ a.isLt,primary_mask _ _ _ _ _ _ _ _ a.isLt]
  simp [adjust,invol]

theorem unaffected (R : RingTape) (z : Masks n) (a : Fin (n+1)) (x : Space)
    (j : ℕ) (h : j < a.val) :
    (trace bits k t e r []).get R (z + adjust a x) j = (trace bits k t e r []).get R z j := by
  have hj := h.trans a.isLt
  have hne : (⟨j,hj⟩ : Fin (n+1)) ≠ a := fun he => h.ne (congrArg Fin.val he)
  funext i
  rw [primary_mask _ _ _ _ _ _ _ _ hj,primary_mask _ _ _ _ _ _ _ _ hj]
  simp [adjust,hne]
end Circuit.Chronology
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
