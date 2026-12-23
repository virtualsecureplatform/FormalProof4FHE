module
public import FormalProof4FHE.TFHE.PBSDiagonalRecovery
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Diagonal
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
/-- Use the joint carry of the ordinary and doubled word. There
are at most three carry intervals and at most 22,272 extra counting
positions per interval. -/
def slot (y u : ℤ) (e : Fin 22272) :=
  u+131072+22272-(e.val:ℤ)+22272*(carry y u-carry y (-131072))

theorem limits (y u : ℤ) (e : Fin 22272) (hu : -131072 ≤ u ∧ u < 131072) :
    0 ≤ slot y u e ∧ slot y u e < 328960 := by
  unfold slot carry
  omega

theorem inject {y u v : ℤ} {e f : Fin 22272} (h : slot y u e = slot y v f) :
    carry y u = carry y v ∧ u - e.val = v - f.val := by
  unfold slot carry at h
  unfold carry
  omega

abbrev Ticket := (Fin 7 → Bool) × Fin 328960

def record (a y u : ℤ) (e : Fin 22272) (h : residue a u) : Ticket :=
  (signs a,⟨(slot y u e).toNat,by
    have := limits y u e ⟨h.1,h.2.1⟩
    omega⟩)

theorem decode {y a b c d u v s t : ℤ} {e f : Fin 22272}
    (h₁ : b = 2*a+2*y) (h₂ : d = 2*c+2*y)
    (ha : residue a u) (hb : residue b v)
    (hc : residue c s) (hd : residue d t)
    (ht : Rectangle.tag a + Rectangle.tag b = Rectangle.tag c + Rectangle.tag d)
    (he : record a y u e ha = record c y s f hc) :
    a - e.val ≡ c - f.val [ZMOD 2^32] := by
  have hs : signs a = signs c := congrArg Prod.fst he
  have hm : (slot y u e).toNat = (slot y s f).toNat := congrArg (fun x => x.2.val) he
  have hp := limits y u e ⟨ha.1,ha.2.1⟩
  have hq := limits y s f ⟨hc.1,hc.2.1⟩
  obtain ⟨hk,hl⟩ := inject (show slot y u e = slot y s f by omega)
  have hr := coarse_pair h₁ ha hb
  rw [hk] at hr
  have hn := recover ht hs (hr.trans (coarse_pair h₂ hc hd).symm)
  have hu := ha.2.2
  have hv := hc.2.2
  rw [Int.ModEq] at hu hv ⊢
  omega
end Circuit.Diagonal
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
