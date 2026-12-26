module
public import FormalProof4FHE.TFHE.PBSFourLast
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Four
open Double
open Triple.Dormant

def bothSlots (i : Suffix) (r : Fin stock.ksRows) :=
  History.adjust (lowSlot i r) (singleRow i r ⟨1,by decide⟩ 1) 1

theorem nonzero_bit (c : Cipher) (i : Suffix) (r : Fin stock.ksRows)
    (h : Direct.digit i r c ≠ 0) : bitRow c (bothSlots i r) = 1 := by
  rw [bothSlots,bit_adjust,lowSlot,bitRow,bitRow,single_eq,single_eq]
  have hz : -2 ≤ Direct.digit i r c ∧ Direct.digit i r c < 2 := by
    unfold Direct.digit ksDigit signedDigit Tail.digit
    simp only [show stock.ksBits = 2 by rfl,show halfStep 2 = 2 by decide]
    omega
  generalize Direct.digit i r c = z at *
  obtain ⟨hl,hu⟩ := hz
  interval_cases z <;> first | decide +kernel | contradiction

theorem length_digit : (∑ _ : Suffix, ∑ _ : RowNo, (1:ℕ)) = 2758 := by
  rw [Finset.sum_const,Finset.sum_const,Finset.card_univ,Finset.card_univ,
    Fintype.card_fin,Fintype.card_fin]
  rfl

theorem sparse_inactive (c : Cipher) (h : ¬ active c) : sparse c := by
  have hz (i : Suffix) (r : Fin stock.ksRows) : Direct.digit i r c = 0 :=
    not_ne_iff.mp fun hh => h ⟨i,r,hh⟩
  unfold sparse zeroCount
  have he (i : Suffix) (r : RowNo) : zeroDigit c i r = 1 := ite_eq_left (hz i r)
  simp only [he,length_digit]
  decide

/-- A binary relation among three active masks uses each switch slot
an even number of times. Hence at least one digit per position is zero. -/
theorem three_sparse (x y z : Cipher)
    (h : ∀ d, bitRow z d = bitRow x d + bitRow y d) :
    sparse x ∨ sparse y ∨ sparse z := by
  have he (i : Suffix) (r : RowNo) :
      1 ≤ zeroDigit x i r + zeroDigit y i r + zeroDigit z i r := by
    by_contra hh
    have hz (a : Cipher) (ha : zeroDigit a i r = 0) :
        bitRow a (bothSlots i r) = 1 := by
      apply nonzero_bit
      intro hn
      exact Nat.zero_ne_one (ha.symm.trans (ite_eq_left hn))
    have ht := h (bothSlots i r)
    rw [hz x (by omega),hz y (by omega),hz z (by omega)] at ht
    exact (by decide : (1:ZMod 2) ≠ 1+1) ht
  have hn : 2758 ≤ zeroCount x + zeroCount y + zeroCount z := by
    rw [← length_digit]
    unfold zeroCount
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun r _ => he i r
  unfold sparse
  omega

theorem dependence4 (x y z w : Cipher) (hx : active x) (hy : Free ⟨[x,x],y⟩)
    (hz : Free ⟨[x,y],z⟩) (hw : ¬ Free ⟨[x,y,z],w⟩) :
    ∃ a b c : ZMod 2, ∀ d,
      bitRow w d = a * bitRow x d + b * bitRow y d + c * bitRow z d := by
  obtain ⟨u,v,hxu,hyu,hxv,hyv⟩ := dual_pair x y hx hy
  obtain ⟨l,hl,hz'⟩ := hz
  change coeff z l = 1 at hz'
  have hxl : coeff x l = 0 := hl _ List.mem_cons_self
  have hyl : coeff y l = 0 := hl _ (by simp)
  let U := History.adjust u l (-coeff z u)
  let V := History.adjust v l (-coeff z v)
  have hU : coeff x U = 1 ∧ coeff y U = 0 ∧ coeff z U = 0 := by
    simp [U,linear,hxl,hyl,hz',hxu,hyu]
  have hV : coeff x V = 0 ∧ coeff y V = 1 ∧ coeff z V = 0 := by
    simp [V,linear,hxl,hyl,hz',hxv,hyv]
  refine ⟨bitRow w U,bitRow w V,bitRow w l,fun d => ?_⟩
  let e := History.adjust (History.adjust (History.adjust d U (-coeff x d))
    V (-coeff y d)) l (-coeff z d)
  have he : ∀ a ∈ [x,y,z], coeff a e = 0 := by
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with h|h|h <;> rw [h] <;>
      simp only [e,linear,hU.1,hU.2.1,hU.2.2,hV.1,hV.2.1,hV.2.2,hxl,hyl,hz'] <;> ring
  have h : bitRow w e = 0 := not_not.mp (fun h => hw (free_of_odd _ _ e he h))
  unfold e at h
  rw [bit_adjust,bit_adjust,bit_adjust,map_neg,map_neg,map_neg] at h
  unfold bitRow at *
  linear_combination h

def viaInput (x y z w : Cipher) (b c : ZMod 2) :=
  ∀ i, bitRow w (axis i 1) =
    bitRow x (axis i 1) + b * bitRow y (axis i 1) + c * bitRow z (axis i 1)

def depends (x y z w : Cipher) :=
  sparse y ∨ sparse z ∨ sparse w ∨ sameBits y w ∨ sameBits z w ∨
    ∃ b c, viaInput x y z w b c

theorem cases4 (x y z w : Cipher) (hx : active x) (hy : Free ⟨[x,x],y⟩)
    (hz : Free ⟨[x,y],z⟩) (hw : ¬ Free ⟨[x,y,z],w⟩) : depends x y z w := by
  obtain ⟨a,b,c,h⟩ := dependence4 x y z w hx hy hz hw
  have h2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases h2 a with ha|ha
  · simp only [ha,zero_mul,zero_add] at h
    rcases h2 b with hb|hb <;> rcases h2 c with hc|hc <;>
      simp only [hb,hc,zero_mul,one_mul,zero_add,add_zero] at h
    · have hi : ¬ active w := by
        intro hh
        obtain ⟨d,_,hd⟩ := available _ hh
        change coeff w d = 1 at hd
        have he := h d
        rw [bitRow,hd,map_one] at he
        exact one_ne_zero he
      exact Or.inr (Or.inr (Or.inl (sparse_inactive w hi)))
    · have he : sameBits z w := by
        intro i r
        rw [← slot_bit,← slot_bit,h]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he))))
    · have he : sameBits y w := by
        intro i r
        rw [← slot_bit,← slot_bit,h]
      exact Or.inr (Or.inr (Or.inr (Or.inl he)))
    · exact (three_sparse _ _ _ h).imp_right fun hu => hu.imp_right Or.inl
  simp only [ha,one_mul] at h
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨b,c,fun i => h _⟩))))

end Circuit.Four
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
