module
public import FormalProof4FHE.TFHE.PBSPolarCount
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Polar
open Triple.Dormant
open Merge (Frame Key maskOf)
variable (t : Twiddles) (b : Fin 1 → Bool) (k : Key) (m : Inputs 1)

set_option exponentiation.threshold 8192

theorem size (n m : ℕ) : Fintype.card (Fin n → Fin m) = m^n := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]

theorem vec_size : Fintype.card Vector = 65536^630 :=
  size stock.n 65536

theorem off_size : Fintype.card Merge.Off = 2048^630 :=
  size stock.n 2048

theorem scaling (p : ℕ) (hp : p * 2786 ≤ 311 * 32^630) :
    p * Fintype.card Frame ≤ 311 * Fintype.card Vector := by
  refine le_trans (Nat.mul_le_mul_left p Merge.size) ?_
  calc
    _ = (p * 2786) * 2048^630 := by rw [off_size,mul_assoc]
    _ ≤ 311 * 32^630 * 2048^630 := Nat.mul_le_mul_right _ hp
    _ = _ := by rw [vec_size,mul_assoc,←mul_pow,show (32:ℕ)*2048=65536 by decide]
end Circuit.Polar
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
