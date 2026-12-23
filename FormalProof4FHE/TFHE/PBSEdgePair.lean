module
public import FormalProof4FHE.TFHE.PBSEdgeKey
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Edge
open Triple.Dormant Double Fiber
variable (t : Twiddles) (b : Fin 1 → Bool) (k : Table) (n : Noise)

def moveAt (d : Direction) (v : Vector) (p : Step) : Step :=
  (p.1 + move d v, translate b k n.2.1 d v p.2.1, translate b k n.2.2 d v p.2.2)

theorem move_inj (d : Direction) (v : Vector) :
    Function.Injective (moveAt b k n d v) := by
  intro x y h
  simp only [moveAt,Prod.mk.injEq] at h
  exact Prod.ext (add_right_cancel h.1) (Prod.ext
    (injective b k n.2.1 d v h.2.1) (injective b k n.2.2 d v h.2.2))

def requests (p : Step) : Cipher × Cipher :=
  let w := join k n p
  (next t b w.1 w.2.1, next t b w.1 w.2.2)

theorem fixed_req (d : Direction) (v : Vector) (p : Step) :
    requests t b k n (moveAt b k n d v p) = requests t b k n p := by
  simp only [requests,join,moveAt,holds]
end Circuit.Edge
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
