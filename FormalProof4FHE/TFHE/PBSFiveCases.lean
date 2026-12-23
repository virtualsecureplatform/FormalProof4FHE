module
public import FormalProof4FHE.TFHE.PBSFiveOdd
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Five
open Double Four Triple.Dormant

abbrev Factors := Oct × Oct × Oct × Oct
def equation (x y z w u : Cipher) (a : Factors) :=
  ∀ l, row u l = a.1 * row x l + a.2.1 * row y l + a.2.2.1 * row z l + a.2.2.2 * row w l

def via (x y z w u : Cipher) (a : Factors) := a.1 ≠ 0 ∧ equation x y z w u a

def depends5 (x y z w u : Cipher) :=
  sparse y ∨ sparse z ∨ sparse w ∨ sparse u ∨ sameBits y u ∨ sameBits z u ∨ sameBits w u ∨
  (∃ a, via x y z w u a) ∨ ∃ q, oddRelation q y z w u

theorem dependence5 (x y z w u : Cipher) (hx : active x) (hy : Free ⟨[x,x],y⟩)
    (hz : Free ⟨[x,y],z⟩) (hw : Free ⟨[x,y,z],w⟩)
    (hu : ¬ Stride.Shiftable ⟨[x,y,z,w],u⟩) :
    ∃ a, equation x y z w u a := by
  have hi : History.independent [w,z,y,x] := by
    refine ⟨?_,?_,?_,available _ hx,trivial⟩
    · simpa only [Free,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
        and_true,and_assoc,and_comm,and_left_comm] using hw
    · simpa only [Free,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
        and_true,and_assoc,and_comm,and_left_comm] using hz
    simpa only [Free,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
      forall_const,and_true,and_self] using hy
  have ht : ¬ Stride.Shiftable ⟨[w,z,y,x],u⟩ := by
    simpa only [Stride.Shiftable,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
      and_true,and_assoc,and_comm,and_left_comm] using hu
  obtain ⟨a,ha⟩ := dependence _ hi _ ht
  refine ⟨(a 3,a 2,a 1,a 0),fun l => ?_⟩
  have hsum (f : Fin 4 → Oct) : (∑ i, f i) = f 0 + f 1 + f 2 + f 3 := Fin.sum_univ_four f
  refine (ha l).trans ((hsum (fun i => a i * row ([w,z,y,x].get i) l)).trans ?_)
  exact (show ∀ a b c d : Oct, a+b+c+d = d+c+b+a from by intros; ac_rfl) _ _ _ _

theorem odd_repr : ∀ a : Oct, modTwo a = 1 → ∃ j, a = (oddRep j : Oct) := by
  decide +kernel

theorem same_bits (x y : Cipher) (h : ∀ d, bitRow y d = bitRow x d) : sameBits x y := by
  intro i r
  rw [← slot_bit,← slot_bit,h]

theorem cases5 (x y z w u : Cipher) (hx : active x) (hy : Free ⟨[x,x],y⟩)
    (hz : Free ⟨[x,y],z⟩) (hw : Free ⟨[x,y,z],w⟩)
    (hu : ¬ Stride.Shiftable ⟨[x,y,z,w],u⟩) : depends5 x y z w u := by
  obtain ⟨⟨a,b,c,d⟩,h⟩ := dependence5 x y z w u hx hy hz hw hu
  by_cases ha : a = 0
  · simp only [equation,ha,zero_mul,zero_add] at h
    have he (l) := congrArg modTwo (h l)
    simp only [map_add,map_mul,to_bit] at he
    have split2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    unfold depends5
    rcases split2 (modTwo b) with hb|hb <;> rcases split2 (modTwo c) with hc|hc <;>
      rcases split2 (modTwo d) with hd|hd <;>
      simp only [hb,hc,hd,zero_mul,one_mul,zero_add,add_zero] at he
    · have hi : ¬ active u := by
        intro hh
        obtain ⟨l,_,hl⟩ := available _ hh
        change coeff u l = 1 at hl
        have ht := he l
        rw [bitRow,hl,map_one] at ht
        exact one_ne_zero ht
      right;right;right;left;exact sparse_inactive u hi
    · right;right;right;right;right;right;left;exact same_bits _ _ he
    · right;right;right;right;right;left;exact same_bits _ _ he
    · right;exact (three_sparse _ _ _ he).imp_right fun h => h.imp_right Or.inl
    · right;right;right;right;left;exact same_bits _ _ he
    · exact (three_sparse _ _ _ he).imp_right fun h => Or.inr (h.imp_right Or.inl)
    · exact (three_sparse _ _ _ he).imp_right fun h => h.imp_right (fun hu => .inr (.inl hu))
    obtain ⟨i,rfl⟩ := odd_repr _ hb
    obtain ⟨j,rfl⟩ := odd_repr _ hc
    obtain ⟨l,rfl⟩ := odd_repr _ hd
    right;right;right;right;right;right;right;right
    exact ⟨(i,j,l),h⟩
  unfold depends5
  right;right;right;right;right;right;right;left
  exact ⟨(a,b,c,d),ha,h⟩

end Circuit.Five
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
