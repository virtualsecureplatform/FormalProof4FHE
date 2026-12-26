module
public import FormalProof4FHE.TFHE.PBSTritSigns
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Trit
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Diagonal (signs coarse approx slot agree)
local notation "D" => signedDigit 2 7

abbrev Ticket := (Fin 7 → Bool) × Fin 284416

def pack : (Short × Fin 328960) ↪ Ticket :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    simp only [Short,Ticket,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    decide))

def record (loop : Bool) (a y u : ℤ) (e : Fin 22272) (h : Diagonal.residue a u) : Ticket :=
  if loop then pack (compress a, (Diagonal.record a y u e h).2)
  else (Diagonal.signs a,⟨(u + 153343 - e.val).toNat,by
    have hs := h.1
    have ht := h.2.1
    omega⟩)

theorem plain {y a c u x : ℤ} {e f : Fin 22272}
    (ha : Diagonal.residue a u) (hc : Diagonal.residue c x)
    (ht : Rectangle.tag a = Rectangle.tag c)
    (he : record false a y u e ha = record false c y x f hc) :
    a - e.val ≡ c - f.val [ZMOD 2^32] := by
  simp only [record,Bool.false_eq_true,↓reduceIte,Prod.mk.injEq,Fin.mk.injEq] at he
  have hn := Diagonal.equal_approx ht he.1
  unfold Diagonal.residue Int.ModEq at *
  omega

theorem doubled {y a b c d u v x z : ℤ} {e f : Fin 22272}
    (h₁ : b = 2*a+2*y) (h₂ : d = 2*c+2*y)
    (ha : Diagonal.residue a u) (hb : Diagonal.residue b v)
    (hc : Diagonal.residue c x) (hd : Diagonal.residue d z)
    (ht : Rectangle.tag a + Rectangle.tag b = Rectangle.tag c + Rectangle.tag d)
    (he : record true a y u e ha = record true c y x f hc) :
    a - e.val ≡ c - f.val [ZMOD 2^32] := by
  have hw := pack.injective (show pack (compress a,(Diagonal.record a y u e ha).2) =
    pack (compress c,(Diagonal.record c y x f hc).2) from he)
  apply joint h₁ h₂ ha hb hc hd ht (congrArg Prod.fst hw)
  have hm : (slot y u e).toNat = (slot y x f).toNat := congrArg (fun p => p.2.val) hw
  have h₃ := Diagonal.limits y u e ⟨ha.1,ha.2.1⟩
  have h₄ := Diagonal.limits y x f ⟨hc.1,hc.2.1⟩
  omega
end Circuit.Trit
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
