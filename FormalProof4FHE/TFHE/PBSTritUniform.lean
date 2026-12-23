module
public import FormalProof4FHE.TFHE.PBSTritRead
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Trit
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Diagonal (mark)
set_option exponentiation.threshold 30000

def hasTicket (loop : Bool) (y : Space) (m : Marks) (t : Suffix → Ticket) (z : Space) :=
  ∃ x e, mark loop x y = m ∧ answer loop x y e = t ∧ x+widen e = z

def possible (loop : Bool) (y : Space) (m : Marks) (z : Space) :=
  ∃ t, hasTicket loop y m t z

theorem ticket_card : Fintype.card Ticket = 2^7*284416 := by
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Fintype.card_fin]

theorem collection : Fintype.card (Suffix → Ticket) = (2^7 * 284416)^394 := by
  rw [Fintype.card_fun,ticket_card,Fintype.card_fin]
  rfl

theorem card :
    Fintype.card (Suffix → Ticket) * 2^2711 ≤ Fintype.card Space := by
  have h : (2^7 * 284416)^394 * 2^2711 ≤ (2:ℕ)^12608 := by decide +kernel
  rw [collection,Smooth.space_card]
  exact h

theorem uniform (loop : Bool) (y : Space) (m : Marks) :
    (𝔼 z, flag (possible loop y m z)) ≤ 1/2^2711 := by
  refine Diagonal.by_card (hasTicket loop y m) 2711 card ?_
  rintro t _ _ ⟨a,e,ha,ha',rfl⟩ ⟨b,f,hb,hb',rfl⟩
  exact read (ha.trans hb.symm) (ha'.trans hb'.symm)
end Circuit.Trit
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
