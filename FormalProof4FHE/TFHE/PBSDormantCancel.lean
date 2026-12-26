module
public import FormalProof4FHE.TFHE.PBSDormantBox
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected
open scoped BigOperators Fin.CommRing
noncomputable section

namespace Triple
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096
namespace Dormant

variable {a b u v : ℤ}

theorem small.add (h : small a u) (k : small b v) : small (a+b) (u+v) := by
  obtain ⟨x,hx,ex⟩ := h
  obtain ⟨y,hy,ey⟩ := k
  exact ⟨x+y,(abs_add_le _ _).trans (add_le_add hx hy),ex.add ey⟩

theorem small.neg (h : small a u) : small a (-u) := by
  obtain ⟨x,hx,ex⟩ := h
  exact ⟨-x,by rwa [abs_neg],ex.neg⟩

theorem small.of_eq (h : small a u) (e : v ≡ u [ZMOD 2^32]) (ha : a ≤ b) : small b v := by
  obtain ⟨x,hx,ex⟩ := h
  exact ⟨x,hx.trans ha,e.trans ex⟩

variable (p q : Trial) (i : RoundIdx) (x y : Stored)

theorem ideal_cancel (hk : p.addr.key = q.addr.key) (h : cancel p q i x y)
    (W : Block) (j : Index) :
    ideal p.addr i x W j + ideal q.addr i y W j = x false j + y false j := by
  have hd (z : Row stock) : digits q.addr i y z = -digits p.addr i x z :=
    eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h z)
  have he (b : Bool) (r : Fin stock.levels) (k : Index) :
      decompose stock.bgBits stock.levels (difference q.addr i y) b r k =
      -decompose stock.bgBits stock.levels (difference p.addr i x) b r k :=
    congrFun (hd (b,r)) k
  simp only [ideal,hd,hk,product,he,mulPoly_apply,convolution,Pi.neg_apply,
    neg_mul,Finset.sum_neg_distrib]
  ring

theorem cancel_step (hk : p.addr.key = q.addr.key) (h : cancel p q i x y)
    (W : Block) (j : Index) :
    small 34 ((p.step i x W false j + q.step i y W false j) - (x false j + y false j)) := by
  obtain ⟨e,he,ce⟩ := advance_mask p.t p.s p.x p.addr i x W
  obtain ⟨f,hf,cf⟩ := advance_mask q.t q.s q.x q.addr i y W
  refine ⟨e j + f j,by rw [abs_le]; have := abs_le.mp (he j); have := abs_le.mp (hf j); omega,?_⟩
  refine (((ce j).add (cf j)).sub_right _).trans ?_
  simp only [Pi.add_apply]
  rw [add_add_add_comm,ideal_cancel p q i x y hk h,add_sub_cancel_left]

def allCancel (R : RingTape) (n : ℕ) :=
  ∀ i : RoundIdx, i.val < n → cancel p q i (p.state R i.val) (q.state R i.val)

def totalMask (R : RingTape) (n : ℕ) := p.state R n false + q.state R n false

theorem accumulated (hk : p.addr.key = q.addr.key) (R : RingTape) (n : ℕ)
    (hn : n ≤ stock.n) (h : allCancel p q R n) (j : Index) :
    small (34*n) (totalMask p q R n j) := by
  induction n with
  | zero =>
    refine ⟨0,by simp,?_⟩
    simp [totalMask,Trial.state_zero,firstAcc,store,Words.shift,Words.extend,table,Int.ModEq]
  | succ n ih =>
    let i : RoundIdx := ⟨n,hn⟩
    have ht := ih (by omega) fun k hlt => h k (by omega)
    have hu : small 34 (totalMask p q R (n+1) j - totalMask p q R n j) := by
      unfold totalMask
      rw [p.state_step R i,q.state_step R i]
      exact cancel_step p q i _ _ hk (h i (Nat.lt_succ_self n)) _ j
    have hv := hu.add ht
    rw [sub_add_cancel] at hv
    exact hv.of_eq (Int.ModEq.refl _) (by omega)

end Dormant
end Triple
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
