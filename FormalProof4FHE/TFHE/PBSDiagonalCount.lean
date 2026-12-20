module
public import FormalProof4FHE.TFHE.PBSDiagonalSingle
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Diagonal
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
set_option exponentiation.threshold 30000

def hasTicket (loop : Bool) (y : Space) (m : Marks) (t : Suffix → Ticket) (z : Space) :=
  ∃ x e, mark loop x y = m ∧ answer x y e = t ∧ x+widen e = z

def possible (loop : Bool) (y : Space) (m : Marks) (z : Space) :=
  ∃ t, hasTicket loop y m t z

theorem ticket_card : Fintype.card Ticket = 2^7*328960 := by
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Fintype.card_fin]

theorem collection : Fintype.card (Suffix → Ticket) = (2^7 * 328960)^394 := by
  rw [Fintype.card_fun,ticket_card,Fintype.card_fin]
  rfl

theorem card :
    Fintype.card (Suffix → Ticket) * 2^2628 ≤ Fintype.card Space := by
  have h : (2^7 * 328960)^394 * 2^2628 ≤ (2:ℕ)^12608 := by decide +kernel
  rw [collection,Smooth.space_card]
  exact h
end Circuit.Diagonal
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
