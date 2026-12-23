module
public import FormalProof4FHE.TFHE.PBSFringeRange
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.SliceCell
open Double Triple.Dormant
abbrev Bin := Fin 2048
abbrev Low := Fin 32

def bin (w : Z) : Bin := ⟨(w.val+16)/32 % 2048, Nat.mod_lt _ (by decide)⟩
def low (w : Z) : Low := ⟨(w.val+16)%32, Nat.mod_lt _ (by decide)⟩

/-- Offset by 16 before code extraction. This also covers the bin
consisting of the last and the first sixteen words. -/
def word (b : Bin) (r : Low) : Z :=
  ⟨(32*b.val+r.val+65520)%65536, Nat.mod_lt _ (by decide)⟩

theorem unpack (b : Bin) (r : Low) :
    bin (word b r) = b ∧ low (word b r) = r := by
  constructor <;> apply Fin.ext <;> simp only [bin,word,low] <;> omega

theorem restore (w : Z) : word (bin w) (low w) = w := by
  apply Fin.ext
  simp only [word,bin,low]
  omega

def parts : Z ≃ Bin × Low where
  toFun w := (bin w, low w)
  invFun br := word br.1 br.2
  left_inv := restore
  right_inv br := Prod.ext (unpack br.1 br.2).1 (unpack br.1 br.2).2

theorem centered (b : Bin) (r : Low) :
    ((((word b r).val+16)%65536 : ℕ):ℤ)-16 = 32*b.val -16 + (r.val:ℤ) := by
  simp only [word]
  omega

theorem error (w : Z) : roundingError w.val 5 = ((low w).val:ℤ)-16 := by
  norm_num [roundingError,halfStep,low]

theorem residual (b : Bin) (r : Low) :
    roundingError (word b r).val 5 = (r.val:ℤ)-16 := by
  rw [error,(unpack b r).2]
end Circuit.SliceCell
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
