module
public import FormalProof4FHE.TFHE.PBSStairGain
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Stair
open Triple.Dormant Nibble
variable (t : Twiddles) (k : Response.Fixed) (f : Hybrid.Registers)
variable (C : Cells) (V : SwitchMasks)

def op (j : ℕ) : Op := (j+j,j+j)

/-- Operation j reads primary j twice. The intervening outputs stay
in the register array and share their original evaluation key. -/
def program : ℕ → List Op
  | 0 => []
  | j+1 => op j :: program j

theorem length (n : ℕ) : (program n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [program,List.length_cons,ih]

def current (j : ℕ) := Native.combine .nand (f j) (f j)

theorem read (n i : ℕ) :
    (replay t k f C (program n) V).regs (n+i) = f i := by
  induction n with
  | zero => rw [zero_add];rfl
  | succ n ih => rw [program,replay,Nat.succ_add,Pinned.preceding,ih]

theorem newest (n : ℕ) :
    Hybrid.query (replay t k f C (program n) V).regs (op n) = current f n := by
  simp only [Hybrid.query,op,read,current]

theorem log_entry (n j : ℕ) (hj : j < n) :
    (replay t k f C (program n) V).log j = current f j := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ hj)
  | succ n ih =>
    rw [program,replay,length,write]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hl|rfl
    · simp only [Function.update_of_ne hl.ne,ih hl]
    simp only [Function.update_self,newest]

def pattern (j : ℕ) : Suffix → Sign := if j < 13 then row j else total 13
def masks : MasksIn 14 := fun j => address (pattern j.val)
end Circuit.Stair
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
