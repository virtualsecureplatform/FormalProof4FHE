module
public import FormalProof4FHE.TFHE.PBSSlideGrid
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Slide
open Double Triple.Dormant Fiber

variable {n : ℕ} (b : Fin (n+1) → Bool) (k : Secret) (t : Twiddles) (w : Sample)
  (e : Fin (n+1) → Word) (a : Fin (n+1)) (d : ℕ) (m : MasksIn (n+1))
open Layer (rearWord entry_leaf entry_nand)
def portion (os : List Op) (j : ℕ) : ℤ :=
  if sourceAt n os j = some a then d else 0

theorem delta (os : List Op) (ha : untouched a os) (j : ℕ) (u : Field) (i : Suffix) :
    rearWord (wires (secret k) t (Circuit.inputs b k (m+shiftBy a d u,e)) os w j) i ≡
      rearWord (wires (secret k) t (Circuit.inputs b k (m,e)) os w j) i +
      portion a d os j * (u i).val [ZMOD 2^32] := by
  by_cases h : sourceAt n os j = some a
  · rw [primary b k t w e a _ os j h,primary b k t w e a _ os j h]
    refine (entry_leaf _ _ _ _ _ _).trans (Int.ModEq.trans ?_
      ((entry_leaf _ _ _ _ _ _).add_right _).symm)
    simp only [portion,h,shiftBy,Pi.add_apply,Prod.snd_add,↓reduceIte,Fin.val_add]
    norm_num [Int.ModEq]
  rw [other b k t w e a d u m os ha j h]
  simp [portion,h]

theorem amount (os : List Op) (o : Op)
    (h : sourceAt n os o.1 = some a ∨ sourceAt n os o.2 = some a) :
    ∃ d, portion a d os o.1 + portion a d os o.2 = 256 := by
  by_cases hx : sourceAt n os o.1 = some a
  · by_cases hy : sourceAt n os o.2 = some a
    · exact ⟨128,by norm_num [portion,hx,hy]⟩
    exact ⟨256,by norm_num [portion,hx,hy]⟩
  exact ⟨256,by norm_num [portion,hx,h.resolve_left hx]⟩

theorem motion (os : List Op) (o : Op) (ha : untouched a os)
    (hd : portion a d os o.1 + portion a d os o.2 = 256) :
    travels fun u => request (secret k) t (Circuit.inputs b k (m + shiftBy a d u,e)) w os o := by
  intro i
  refine ⟨rearWord (request (secret k) t (Circuit.inputs b k (m,e)) w os o) i,fun u => ?_⟩
  dsimp only [request]
  refine (entry_nand _ _ _).trans (((delta b k t w e a d m os ha o.1 u i).neg.sub
    (delta b k t w e a d m os ha o.2 u i)).trans ?_)
  refine Int.ModEq.trans ?_ ((entry_nand _ _ _).sub_right _).symm
  apply congrArg (fun z : ℤ => z % 2^32)
  linear_combination -((u i).val:ℤ)*hd

end Circuit.Slide
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
