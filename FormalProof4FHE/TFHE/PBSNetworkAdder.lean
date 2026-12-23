module
public import FormalProof4FHE.TFHE.PBSNetworkSize
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Program
open Double Triple.Dormant Fiber
/-- Two full adders with a shared carry wire. Inputs are a₀, b₀,
carry-in, a₁, b₁. Sum wires are 12, 21 and 22, low bit first. -/
def adder : List Op :=
  [(0,1),(0,5),(1,5),(6,7),(8,2),(8,9),(2,9),(10,11),(5,9),
   (3,4),(3,14),(4,14),(15,16),(17,13),(17,18),(13,18),(19,20),(14,18)]

def halfSum (x y : Bool) : Bool :=
  let N := Gate.nand.truth
  N (N x (N x y)) (N y (N x y))

def carry (x y z : Bool) : Bool :=
  let N := Gate.nand.truth
  N (N x y) (N (halfSum x y) z)

theorem full_add (x y z : Bool) :
    (halfSum (halfSum x y) z).toNat + 2 * (carry x y z).toNat =
      x.toNat + y.toNat + z.toNat := by
  cases x <;> cases y <;> cases z <;> rfl

def number (f : ℕ → Bool) := (f 12).toNat + 2*(f 21).toNat + 4*(f 22).toNat

def intended (b : Fin 5 → Bool) :=
  ((b 0).toNat + 2*(b 3).toNat) + ((b 1).toNat + 2*(b 4).toNat) + (b 2).toNat

set_option maxRecDepth 8000 in
theorem addition (b : Fin 5 → Bool) : number (plaintext b adder) = intended b := by
  let k := carry (b 0) (b 1) (b 2)
  change (halfSum (halfSum (b 0) (b 1)) (b 2)).toNat +
    2*(halfSum (halfSum (b 3) (b 4)) k).toNat + 4*(carry (b 3) (b 4) k).toNat = _
  unfold intended
  have h₀ := full_add (b 0) (b 1) (b 2)
  have h₁ := full_add (b 3) (b 4) k
  unfold k at *
  omega

theorem checked_adder : check 5 64 1 adder := by decide +kernel

theorem adder64 (bits : Fin 5 → Bool) (rows : RowLaws stock) (t : Twiddles) :
    (stockLaw rows 5).real (Set.ofPred (failure bits t 64 adder)) ≤ 1/2^40 :=
  joint bits rows t adder checked_adder
end Circuit.Program
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
