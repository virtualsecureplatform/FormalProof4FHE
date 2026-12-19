module
public import FormalProof4FHE.TFHE.PBSCapacityAngles
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Capacity
open Double Triple.Dormant Fiber

set_option exponentiation.threshold 2048

theorem ring_size : Fintype.card RingTape = 2^123863040 := by
  simp only [RingTape,RoundIdx,Block,Row,Index,Word,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_prod,Fintype.card_bool,← pow_mul]
  apply congrArg (fun k : ℕ => 2^k)
  decide +kernel

abbrev Lows := Fin (ksTerms stock) × Fin (halfStep stock.ksBits)
abbrev Highs := Fin (brTerms stock)

def rowsSplit : RowWords ≃ ((Lows → Z) × (Highs → Word)) where
  toFun r := (fun i => r (.inl i),fun i => r (.inr i))
  invFun v i := match i with
    | .inl j => v.1 j
    | .inr j => v.2 j
  left_inv r := by funext i;cases i <;> rfl
  right_inv _ := rfl

theorem row_size : Fintype.card RowWords = 2^123951296 := by
  refine (Fintype.card_congr rowsSplit).trans ?_
  simp only [Fintype.card_prod,Lows,Highs,Z,Word,Fintype.card_fun,Fintype.card_fin,
    show 65536 = 2^16 by decide,← pow_mul,← pow_add]
  apply congrArg (fun k : ℕ => 2^k)
  decide +kernel

theorem secret_size : Fintype.card Secret ≤ 2^1418 := by
  simp only [Secret,RoundIdx,Suffix,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin]
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show 3 ≤ 2^2 by decide) _)).trans
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by decide +kernel)

theorem input_size (n : ℕ) : Fintype.card (Inputs n) = 2^(32800*n) := by
  simp only [Inputs,MasksIn,RightMask,Prefix,RoundIdx,Suffix,Word,Fintype.card_prod,
    Fintype.card_fun,Fintype.card_fin,← pow_mul,← pow_add]
  apply congrArg (fun k : ℕ => 2^k)
  rw [show stock.n = 630 from rfl,show switched stock = 394 from rfl]
  ring


end Circuit.Capacity
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
