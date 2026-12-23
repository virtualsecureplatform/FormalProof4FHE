module
public import FormalProof4FHE.TFHE.PBSTritCarry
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

abbrev Short := Fin 3 × (Fin 5 → Bool)
def compress (a : ℤ) : Short :=
  (symbol (D a 1),fun i => Diagonal.signs a ⟨i.val+2,by omega⟩)

theorem restore {a b c d : ℤ}
    (ht : Rectangle.tag a + Rectangle.tag b = Rectangle.tag c + Rectangle.tag d)
    (he : approx b - 2*approx a ≡ approx d - 2*approx c [ZMOD 2^32])
    (hs : compress a = compress c) : Diagonal.signs a = Diagonal.signs c := by
  have hh := symbol_eq (digit_interval a 1).2 (digit_interval c 1).2 (congrArg Prod.fst hs)
  funext i
  by_cases h : i.val < 2
  · have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl|rfl
    · rw [Diagonal.signs,Diagonal.signs,lower ht he hh.1]
    simpa only [Diagonal.signs,decide_eq_decide] using hh.2
  let j : Fin 5 := ⟨i.val-2,by omega⟩
  have hf : (⟨j.val+2,by omega⟩ : Fin 7) = i := Fin.ext (by simp only [j];omega)
  have hj := congrFun (congrArg Prod.snd hs) j
  change Diagonal.signs a ⟨j.val+2,by omega⟩ = Diagonal.signs c ⟨j.val+2,by omega⟩ at hj
  rw [hf] at hj
  exact hj

theorem joint {y a b c d u v x z : ℤ} {e f : Fin 22272}
    (h₁ : b = 2*a+2*y) (h₂ : d = 2*c+2*y)
    (ha : Diagonal.residue a u) (hb : Diagonal.residue b v)
    (hc : Diagonal.residue c x) (hd : Diagonal.residue d z)
    (ht : Rectangle.tag a + Rectangle.tag b = Rectangle.tag c + Rectangle.tag d)
    (hs : compress a = compress c)
    (hm : slot y u e = slot y x f) :
    a - e.val ≡ c - f.val [ZMOD 2^32] := by
  have hr := Diagonal.coarse_pair h₁ ha hb
  rw [(Diagonal.inject hm).1] at hr
  have hn := restore ht (hr.trans (Diagonal.coarse_pair h₂ hc hd).symm) hs
  refine Diagonal.decode h₁ h₂ ha hb hc hd ht ?_
  exact Prod.ext hn (Fin.ext (congrArg Int.toNat hm))
end Circuit.Trit
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
