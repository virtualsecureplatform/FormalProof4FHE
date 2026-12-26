module
public import FormalProof4FHE.TFHE.PBSTicketWords
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Ticket
open Triple.Dormant
open scoped ENNReal
structure Table where
  low : List ℕ
  high : List ℕ
  validLow : Mass.check low stock.lowBits stock.keySD
    (Mass.depth low stock.lowBits stock.keySD)
  validHigh : Mass.check high 32 stock.bkSD
    (Mass.depth high 32 stock.bkSD)

variable (q : Table)

def rows : RowLaws stock where
  ks := Mass.checked q.low q.validLow
  br := Mass.checked q.high q.validHigh

def weights : RowSlot → List ℕ
  | .inl _ => q.low
  | .inr _ => q.high

theorem inhabited {xs : List ℕ} (h : 0 < xs.sum) : Nonempty (Sample xs) :=
  ⟨(false,⟨0,h⟩)⟩

instance hasInput : Nonempty (Sample q.high) :=
  inhabited (Mass.checked_nonempty q.validHigh)

instance hasRow (i : RowSlot) : Nonempty (Sample (weights q i)) := by
  cases i
  · exact inhabited (Mass.checked_nonempty q.validLow)
  exact hasInput q

theorem input_word : (uniform (Sample q.high)).map (draw 32 q.high) = operand (rows q) :=
  (words _ _).trans (mass_word_law _ _).symm

theorem key_word (i : RowSlot) :
    (uniform (Sample (weights q i))).map (draw (precision stock (some i)) (weights q i)) =
      rowLaw (rows q) i := by
  cases i
  · exact (words _ _).trans (mass_word_law _ _).symm
  · exact input_word q
end Circuit.Ticket
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
