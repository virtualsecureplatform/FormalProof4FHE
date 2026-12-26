module
public import FormalProof4FHE.TFHE.PBSMinorRelation
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Minor
open Double Triple.Dormant Fiber

abbrev Small := Fin 5
def twice (a : Small) : Z := 2*((a.val:Z)-2)

theorem repeated (x y z w : Cipher) (hx : active x) (h : multiple x y)
    (hn : ¬difference x y z w) :
    ∃ a, relation x y z w (twice a) 0 := by
  obtain ⟨d,hd,ha⟩ := unit x hx
  have ht := equation (parallel_null x y h hd ha) hn
  obtain ⟨p,hp,he⟩ := hd z
  obtain ⟨q,hq,hf⟩ := hd w
  rw [abs_le] at hp hq
  rw [lin_eval,lin_eval,zero,zero,he,hf] at ht
  refine ⟨⟨(p-q+2).toNat,by omega⟩,?_⟩
  have hs : ((p-q+2).toNat:ℤ) = p-q+2 := by omega
  rw [twice]
  simp only
  rw [←Int.cast_natCast,hs,Int.cast_add,Int.cast_sub,Int.cast_ofNat]
  simp only [sub_self,zero_mul,add_zero,add_sub_cancel_right,←mul_sub] at ht ⊢
  exact ht

theorem shared (x y : Cipher) (h : multiple x y) : ¬Coincide.either x y := by
  rintro (⟨d,hx,hy⟩|⟨d,hy,hx⟩)
  all_goals rcases h with h|h <;> simp only [h,Pi.neg_apply,hx] at hy <;> revert hy <;> decide
end Circuit.Minor
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
