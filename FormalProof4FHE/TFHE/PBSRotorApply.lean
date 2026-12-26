module
public import FormalProof4FHE.TFHE.PBSRotorRotate
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Rotor
open Double Triple.Dormant Transcript
open scoped Classical
open ShuffleSum (preimage disp fibres)
open Letters (Alphabet)

variable {r : ℕ} (W : Fin r → C)

theorem range (a : C) (hl : 3 ≤ a.val) (hu : a.val ≤ 29) :
    checker 2620000000 15 4 a := by
  by_cases h3 : a.val < 6
  · have h := check3 ⟨a.val-3,by omega⟩
    convert h using 1; exact Fin.ext (by simp; omega)
  by_cases h6 : a.val < 9
  · have h := check6 ⟨a.val-6,by omega⟩
    convert h using 1; exact Fin.ext (by simp; omega)
  by_cases h9 : a.val < 12
  · have h := check9 ⟨a.val-9,by omega⟩
    convert h using 1; exact Fin.ext (by simp; omega)
  by_cases h12 : a.val < 15
  · have h := check12 ⟨a.val-12,by omega⟩
    convert h using 1; exact Fin.ext (by simp; omega)
  by_cases h15 : a.val < 18
  · have h := check15 ⟨a.val-15,by omega⟩
    convert h using 1; exact Fin.ext (by simp; omega)
  by_cases h18 : a.val < 21
  · have h := check18 ⟨a.val-18,by omega⟩
    convert h using 1; exact Fin.ext (by simp; omega)
  by_cases h21 : a.val < 24
  · have h := check21 ⟨a.val-21,by omega⟩
    convert h using 1; exact Fin.ext (by simp; omega)
  by_cases h24 : a.val < 27
  · have h := check24 ⟨a.val-24,by omega⟩
    convert h using 1; exact Fin.ext (by simp; omega)
  have h := check27 ⟨a.val-27,by omega⟩
  convert h using 1; exact Fin.ext (by simp; omega)

def input (a : C) (i : Fin r) := point (a*W i)

theorem transfer {M : ℕ} (a : C) (ha : odd a) (hf : fibres (mark ∘ W) M) :
    fibres (Letters.letter ∘ input W a) M := by
  have he (t : Fin r → Alphabet) :
      disp (Letters.letter ∘ input W a) t = lift a (disp (mark ∘ W) t) := by
    simp only [disp,Function.comp_apply,input,turn,map_sum]
  exact ShuffleSum.compress _ _ hf fun x y h =>
    faithful a ha (((he x).symm.trans h).trans (he y))
end Circuit.Rotor
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
