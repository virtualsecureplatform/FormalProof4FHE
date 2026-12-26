module
public import FormalProof4FHE.TFHE.PBSEighthSize
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Eighth
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
open Quarter (low gain scale)
variable {n : ℕ}
set_option exponentiation.threshold 18000

variable (cs : Fin n → Cipher) (q : Tuple n)

def activeSet := Finset.univ.filter fun j => ¬low (q j)

theorem scale_four (hq : q ∈ Harmonic.residual (requests cs)) (ha : ¬Quarter.basic q) :
    (fun j => 4*q j) ∈ Harmonic.residual (requests cs) := by
  rw [Harmonic.mem]
  constructor
  · intro hh
    refine ha fun j => ?_
    change q j+q j+(q j+q j) = 0
    exact (show q j+q j+(q j+q j) = 4*q j by ring).trans (congrFun hh j)
  intro d
  have he := ((Harmonic.mem _ _).mp hq).2 d
  simp only [Harmonic.dot,mul_assoc,←Finset.mul_sum]
  rw [show (∑ j, q j * requests cs d j) = 0 from he,mul_zero]

theorem support (hs : ¬Sparse.small cs 922)
    (hq : q ∈ Harmonic.residual (requests cs)) (ha : ¬Quarter.basic q) :
    923 ≤ (activeSet q).card := by
  have he : Sparse.supp (fun j => 4*q j) = activeSet q := by
    ext j
    have hh : 4*q j = q j+q j+(q j+q j) := by ring
    rw [activeSet,Sparse.supp,Finset.mem_filter,Finset.mem_filter,ne_eq,Quarter.low,hh]
  rw [←he]
  exact lt_of_not_ge (show ¬(Sparse.supp (fun j => 4*q j)).card ≤ 922
    from fun h => hs ⟨_,scale_four cs q hq ha,h⟩)
end Circuit.Eighth
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
