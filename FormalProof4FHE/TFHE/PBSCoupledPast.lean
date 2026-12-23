module
public import FormalProof4FHE.TFHE.PBSCoupledRow
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Coupled
open Triple.Dormant Energy

open scoped ENNReal
variable (s : Setup stock) (t : Twiddles) (c : ℤ) (lut : LUT)

def attempt (y : Errors stock) : Trial := ⟨t,s,c,y,lut⟩

def hold (w : RoundIdx → Poly) (R : RingTape) (k : ℕ) (g : Stored → ℝ) (y : Errors stock) :=
  let p := attempt s t c lut y
  p.weight w R k * g (p.state R k) * Real.exp (-p.fee k)

theorem hold_nonneg (w : RoundIdx → Poly) (R : RingTape) (k : ℕ)
    (g : Stored → ℝ) (hg : ∀ u, 0 ≤ g u) (y : Errors stock) :
    0 ≤ hold s t c lut w R k g y :=
  mul_nonneg (mul_nonneg (Trial.weight_nonneg _ _ _ _) (hg _)) (Real.exp_pos _).le

theorem fixed (w : RoundIdx → Poly) (R : RingTape) (k : ℕ)
    (g : Stored → ℝ) (hk : k ≤ stock.n) :
    Earlier (k*width stock) (hold s t c lut w R k g) := by
  intro j hj x y h
  let p := attempt s t c lut x
  let q := attempt s t c lut y
  have ha : p.addr = q.addr := s.address_eq c h
  have hs (m : ℕ) (hm : m ≤ k) : p.state R m = q.state R m :=
    (withRing s R).acc_eq (backend t _) c lut h m (hm.trans hk)
      ((Nat.mul_le_mul_right _ hm).trans hj)
  have hd (m : ℕ) : p.started m = q.started m := by
    unfold Trial.started
    rw [ha]
    rfl
  have hc : p.clean R k = q.clean R k := by
    apply propext
    unfold Trial.clean
    refine forall_congr' fun i => imp_congr_right fun hi => ?_
    rw [hs i.val hi.le]
    simp only [Trial.omitted,Trial.omittedAt,hd,ha]
  have ht : p.total w R k = q.total w R k := by
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Trial.valueAt,ha,hs i (Finset.mem_range.mp hi).le]
  change p.weight w R k * g (p.state R k) * Real.exp (-p.fee k) =
    q.weight w R k * g (q.state R k) * Real.exp (-q.fee k)
  rw [Trial.weight,Trial.weight,hc,ht,hs k le_rfl,Trial.fee,Trial.fee,hd]

def stable := ∀ x : Errors stock, (s.address c x).mask = (s.address c 0).mask

theorem fixed_test (h : stable s c) (w : RoundIdx → Poly)
    (hw : ∀ i j, |w i j| ≤ 1) (i : RoundIdx) (y : Errors stock) :
    (attempt s t c lut y).Test (exponent (w i))
      (fun old => Real.exp ((attempt s t c lut 0).valueAt w i old)) := by
  have ha : (attempt s t c lut y).addr.mask = (attempt s t c lut 0).addr.mask := h y
  have he : (attempt s t c lut y).valueAt w i = (attempt s t c lut 0).valueAt w i := by
    funext old
    simp only [Trial.valueAt,difference,ha]
  rw [← he]
  exact Trial.test_exp _ _ hw i

theorem fixed_weights (h : stable s c) (y : Errors stock) :
    (attempt s t c lut y).weights = (attempt s t c lut 0).weights := by
  have ha : (attempt s t c lut y).addr.mask = (attempt s t c lut 0).addr.mask := h y
  funext i j
  simp only [Trial.weights,Trial.pos,AddressData.target,AddressData.shift,ha]
  rfl

end Coupled
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
