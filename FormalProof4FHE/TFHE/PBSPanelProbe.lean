module
public import FormalProof4FHE.TFHE.PBSPanelBlocks
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Panel
open Triple.Dormant Nibble
variable (x c : Cipher) (R : Col → Cipher) (g : Suffix → Col)

def supply :=
  ∀ k, ∃ i r, g i = k ∧ Direct.digit i r x = 0 ∧ Direct.digit i r c ≠ 0

theorem choose_sign (i : Suffix) (r : Fin stock.ksRows) (hc : Direct.digit i r c ≠ 0) :
    ∃ (m : Fin (halfStep stock.ksBits)) (a : Z), coeff c (singleRow i r m a) = 1 := by
  have hh : slot (Direct.digit i r c) < halfStep stock.ksBits := active_slot_lt stock.ksBits stock.ksRows _ r hc
  refine ⟨⟨_,hh⟩,-digitSign (Direct.digit i r c),?_⟩
  rw [single_eq,ite_eq_left rfl]
  unfold digitSign
  split
  · norm_num
  norm_num

theorem columns (hg : grouped c R g) (hs : supply x c g) :
    probes x c R := by
  intro k
  obtain ⟨i,r,hk,hx,hc⟩ := hs k
  obtain ⟨m,a,ha⟩ := choose_sign c i r hc
  refine ⟨singleRow i r m a,single x i r m a hx,ha,fun j => ?_⟩
  rw [subrow c R g hg,ha,hk]
end Circuit.Panel
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
