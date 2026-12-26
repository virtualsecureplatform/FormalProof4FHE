module
public import FormalProof4FHE.TFHE.PBSEdgeSingle
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Edge
open Triple.Dormant Double Fiber
set_option exponentiation.threshold 8192
variable (t : Twiddles) (b : Fin 1 → Bool) (k : Table) (n : Noise)

def plot (z : Cipher × Cipher) (W : SwitchMasks) :=
  Coincide.same (withRing (secret k.1) k.2) n.1 z.1 z.2 W ∧ Coincide.either z.1 z.2

theorem varied (u : Vector) (p : Step) :
    separate t b (join k n (shuffle t b k n u p)) =
      plot k n (requests t b k n p) (p.1 + move (select (requests t b k n p)) u) := by
  change plot k n (requests t b k n (vary t b k n u p)) (p.1 + move (select (requests t b k n p)) u) = _
  unfold vary
  rw [fixed_req]

theorem account :
    (𝔼 p, flag (separate t b (join k n p))) ≤ 1/2^6930 := by
  apply perm_bound _ (shuffle t b k n)
  intro p
  simp only [varied]
  exact one_side (withRing (secret k.1) k.2) n.1 (requests t b k n p) p.1
end Circuit.Edge
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
