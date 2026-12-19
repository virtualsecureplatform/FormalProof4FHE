module
public import FormalProof4FHE.TFHE.PBSSchurPositions
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Schur
open Double Triple.Dormant Fiber Smooth Rectangle
def fixed (a : ℤ) := (Smooth.residual a).choose + 131072
abbrev Entry := TailCode × Location

def amount (a : ℤ) (q : Entry) := rate a q.1

theorem amount_pos (a : ℤ) (q : Entry) : 0 ≤ amount a q := rate_nonneg _ _

def limit : ℝ := ((8064:ℝ)/1000)^6 * 10 * 63712591872

theorem sum_amount (a : ℤ) : (∑ q, amount a q) ≤ limit * rent a := by
  rw [Fintype.sum_prod_type]
  simp only [amount,Finset.sum_const,Finset.card_univ,locations,nsmul_eq_mul,
    Nat.cast_ofNat,← Finset.mul_sum]
  unfold limit
  refine (mul_le_mul_of_nonneg_left (sum_rate a) (by positivity)).trans ?_
  exact le_of_eq (by ring)

def target (a : ℤ) (q : Entry) (j : Rest → Fin 4) (z : ℤ × ℤ → ℤ) :=
  (∑ r, val (j (q.1 r)) * Words.gadget 2 7 r) + z (coordinates (fixed a) q.2) - 153344

theorem coord (a b c d : ℤ) (hu : alternating a b c d = 0)
    (ht : Rectangle.tag a - Rectangle.tag b - Rectangle.tag c + Rectangle.tag d = 0)
    (m n : Fin 22272) :
    ∃ q, amount a q = rent d ∧
      b - m.val ≡ target a q Prod.fst Prod.fst [ZMOD 2^32] ∧
      c - n.val ≡ target a q (fun x => x.2.1) Prod.snd [ZMOD 2^32] := by
  obtain ⟨B,hb⟩ := Smooth.residual b
  obtain ⟨C,hc⟩ := Smooth.residual c
  obtain ⟨D,hd⟩ := Smooth.residual d
  have h := residual_eq _ _ _ _ _ _ _ _ hu ht (Smooth.residual a).choose_spec hb hc hd
  unfold alternating at h
  obtain ⟨p,hp⟩ := locate (fixed a) (B+153344-m.val) (C+153344-n.val)
    (by omega) (by omega) (by unfold fixed;omega)
  refine ⟨(code b c d,p),rate_eq _ _ _ _ hu ht,?_,?_⟩
  · simp only [target,code,val_idx,hp,signedDigit_sum]
    rw [show expandedWord b 2 7 + (B+153344-(m.val:ℤ))-153344 =
      expandedWord b 2 7+B-m.val by ring]
    exact ((show b ≡ expandedWord b 2 7 + B [ZMOD 2^32] by
      simpa only [add_sub_cancel,sub_add_cancel,add_comm] using hb.2.2.add_right (expandedWord b 2 7)).sub_right _)
  simp only [target,code,val_idx,hp,signedDigit_sum]
  rw [show expandedWord c 2 7 + (C+153344-(n.val:ℤ))-153344 =
    expandedWord c 2 7+C-n.val by ring]
  exact ((show c ≡ expandedWord c 2 7 + C [ZMOD 2^32] by
    simpa only [add_sub_cancel,sub_add_cancel,add_comm] using hc.2.2.add_right (expandedWord c 2 7)).sub_right _)
end Circuit.Schur
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
