module
public import FormalProof4FHE.TFHE.PBSPinnedCertified
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Stair
open Triple.Dormant Nibble

/-- One of three actual primary mask words. Self-NAND doubles and
negates it, giving one nonzero low signed field or none. -/
abbrev Sign := Option Bool

def word : Sign → Word
  | none => 0
  | some true => ⟨131072,by decide⟩
  | some false => ⟨2^32-131072,by decide⟩

def value : Sign → ℤ
  | none => 0
  | some true => 1
  | some false => -1

def doubled (w : Word) : High :=
  BitVec.ofInt 32 Gate.nand.form.left * BitVec.ofInt 32 w.val +
  BitVec.ofInt 32 Gate.nand.form.right * BitVec.ofInt 32 w.val + 0#32

theorem digit (a : Sign) (r : Fin stock.ksRows) :
    ksDigit stock (doubled (word a)).toNat r = if r.val = 0 then -value a else 0 := by
  change Fin 7 at r
  rcases a with (_|(_|_)) <;> fin_cases r <;> decide +kernel
end Circuit.Stair
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
