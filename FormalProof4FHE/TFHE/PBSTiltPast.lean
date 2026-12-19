module
public import FormalProof4FHE.TFHE.PBSTiltWeight
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Tilt
open Triple.Dormant Energy

open Coupled (attempt Earlier)

open scoped ENNReal
variable (s : Setup stock) (t : Twiddles) (c : ℤ) (lut : LUT)

def hold (w : Forecast) (R : RingTape) (k : ℕ) (g : Stored → ℝ) (y : Errors stock) :=
  let p := attempt s t c lut y
  mass p w R k * g (p.state R k) * Real.exp (-p.fee k)

theorem hold_nonneg (w : Forecast) (R : RingTape) (k : ℕ)
    (g : Stored → ℝ) (hg : ∀ u, 0 ≤ g u) (y : Errors stock) :
    0 ≤ hold s t c lut w R k g y :=
  mul_nonneg (mul_nonneg (mass_nonneg _ _ _ _) (hg _)) (Real.exp_pos _).le

theorem fixed (w : Forecast) (R : RingTape) (k : ℕ)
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
  have ht : total p w R k = total q w R k := by
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [hs i (Finset.mem_range.mp hi).le]
  change mass p w R k * g (p.state R k) * Real.exp (-p.fee k) =
    mass q w R k * g (q.state R k) * Real.exp (-q.fee k)
  rw [mass,mass,hc,ht,hs k le_rfl,Trial.fee,Trial.fee,hd]


end Tilt
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
