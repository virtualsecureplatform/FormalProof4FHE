module
public import FormalProof4FHE.TFHE.PBSThirdGrid
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Double
open Triple.Dormant

theorem sub_left (d e u : Poly) :
    mulPoly (d-e) u = mulPoly d u - mulPoly e u := by
  funext i
  simp only [mulPoly_apply,convolution,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]

variable (p q : Trial) (i : RoundIdx) (x y : Stored)

/-- The two trials share every row of each ring table. Equality refers to
the actual signed polynomials, including the body. -/
def equalDigits := ∀ z, digits p.addr i x z = digits q.addr i y z

theorem difference_spread (h : ¬ equalDigits p q i x y) :
    Spreads (fun W => p.step i x W false - q.step i y W false) := by
  have he : ∃ z j, (digits p.addr i x z - digits q.addr i y z) j ≠ 0 := by
    by_contra! hn
    exact h (fun z => sub_eq_zero.mp (funext (hn z)))
  obtain ⟨z,j,hj⟩ := he
  have bound (a : AddressData stock) (old : Stored) : |digits a i old z j| ≤ 32 := by
    have hu := digits_small a i old z j
    rw [show maxDigit stock = 32 by decide +kernel] at hu
    exact_mod_cast hu
  have hb : |(digits p.addr i x z - digits q.addr i y z) j| ≤ 64 := by
    rw [Pi.sub_apply,abs_le]
    have := abs_le.mp (bound p.addr x)
    have := abs_le.mp (bound q.addr y)
    omega
  refine ⟨fun W => ideal p.addr i x W - ideal q.addr i y W,fun target => ?_⟩
  obtain ⟨u,hu⟩ := pair_image _ _ hj hb target
  rw [sub_left] at hu
  refine ⟨moveRow z u,fun W k => ?_⟩
  obtain ⟨e,he,ce⟩ := advance_mask p.t p.s p.x p.addr i x (moveRow z u W)
  obtain ⟨f,hf,cf⟩ := advance_mask q.t q.s q.x q.addr i y (moveRow z u W)
  refine ⟨e k-f k,by rw [abs_le]; have := abs_le.mp (he k); have := abs_le.mp (hf k); omega,?_⟩
  refine ((ce k).sub (cf k)).trans ?_
  simp only [Pi.add_apply,Pi.sub_apply]
  rw [add_sub_add_comm]
  apply Int.ModEq.add_right
  refine ((move_ideal p.addr i x z u W k).sub (move_ideal q.addr i y z u W k)).trans ?_
  simp only [Pi.add_apply]
  rw [add_sub_add_comm]
  exact (hu k).add_left _

theorem equal_step (hk : p.addr.key = q.addr.key) (h : equalDigits p q i x y)
    (W : Block) (j : Index) :
    small 34 ((p.step i x W false j - q.step i y W false j) - (x false j - y false j)) := by
  obtain ⟨e,he,ce⟩ := advance_mask p.t p.s p.x p.addr i x W
  obtain ⟨f,hf,cf⟩ := advance_mask q.t q.s q.x q.addr i y W
  refine ⟨e j - f j,by rw [abs_le]; have := abs_le.mp (he j); have := abs_le.mp (hf j); omega,?_⟩
  refine (((ce j).sub (cf j)).sub_right _).trans ?_
  have hx (b : Bool) (r : Fin stock.levels) (k : Index) :
      decompose stock.bgBits stock.levels (difference p.addr i x) b r k =
      decompose stock.bgBits stock.levels (difference q.addr i y) b r k :=
    congrFun (h (b,r)) k
  simp only [Pi.add_apply,ideal,hk,product,hx,show ∀ z, digits p.addr i x z =
    digits q.addr i y z from h,mulPoly_apply,convolution]
  rw [Int.ModEq]
  congr 1
  ring

theorem equal_diff (h : equalDigits p q i x y) (j : Index) :
    small 16384 ((shiftDiff (angle p.addr i) (x false) +
      shiftDiff (angle q.addr i) (-(y false))) j) := by
  let u := difference p.addr i x false j
  let v := difference q.addr i y false j
  have he : expandedWord u 6 3 = expandedWord v 6 3 := by
    rw [← signedDigit_sum,← signedDigit_sum]
    apply Finset.sum_congr rfl
    intro r _
    have ht : signedDigit 6 3 u r = signedDigit 6 3 v r := congrFun (h (false,r)) j
    rw [ht]
  have ht := (round_small u).add (round_small v).neg
  rw [he,← sub_eq_add_neg,sub_sub_sub_cancel_right] at ht
  unfold u v at ht
  rw [diff_eq,diff_eq] at ht
  rw [map_neg,← sub_eq_add_neg,Pi.sub_apply]
  apply ht.of_eq _ le_rfl
  exact (Int.ModEq.sub (Int.emod_emod _ _) (Int.emod_emod _ _)).symm

end Circuit.Double
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
