module
public import FormalProof4FHE.TFHE.PBSTiltPrice
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Tilt
open Triple.Dormant Energy

variable (p : Trial) (r : ℤ) (R : RingTape) (i : RoundIdx)

theorem body_term :
    readBody p (bodyWeight p r i) (position (p.pos i)) i (p.state R i.val) =
      214272*(r:ℝ)*(p.trace R).term (i,0) := by
  have hw : (p.trace R).weight i 0 = -selector (p.s.key i) * sign (p.pos i) := rfl
  have hc : (p.trace R).coeff i 0 = difference p.addr i (p.state R i.val) true
      (position (p.pos i)) := rfl
  rw [RotationData.term,hw,hc,show 32 - stock.levels * stock.bgBits = 14 by decide +kernel,
    readBody,bodyWeight,Int.cast_mul]
  ring

theorem mask_term :
    p.valueAt (maskWeight p r) i (p.state R i.val) =
      (r:ℝ) * p.valueAt p.weights i (p.state R i.val) := by
  simp only [Trial.valueAt,Primitive.score,maskWeight,Int.cast_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem project_term :
    (project p r).term i (p.state R i.val) =
      (6696*(r:ℝ)) * ∑ j, (p.trace R).term (i,j) := by
  simp only [project,blend,body_term,mask_term]
  rw [Fin.sum_univ_succ (n := 1024), p.sum_mask]
  ring

open Coupled (attempt)

theorem project_total (s : Setup stock) (t : Twiddles) (c : ℤ) (lut : LUT)
    (hs : Coupled.stable s c) (y : Errors stock) :
    total (attempt s t c lut y) (project (attempt s t c lut 0) r) R stock.n =
    (6696*(r:ℝ)) * Direct.score (attempt s t c lut y) R := by
  let q := attempt s t c lut y
  let u := attempt s t c lut 0
  have ha : q.addr.mask = u.addr.mask := hs y
  have hk : q.addr.key = u.addr.key := rfl
  have hv : q.s.key = u.s.key := rfl
  have hw : q.weights = u.weights := Coupled.fixed_weights s t c lut hs y
  have hm : maskWeight q r = maskWeight u r := by
    funext j k
    rw [maskWeight,maskWeight,hw]
  have hp (j : RoundIdx) : q.pos j = u.pos j := by
    simp only [Trial.pos,AddressData.target,AddressData.shift,ha,hk]
  have he (j : RoundIdx) (old : Stored) : (project u r).term j old = (project q r).term j old := by
    simp only [project,hm,bodyWeight,hv,hp,Trial.valueAt,readBody,difference,ha]
  change total q (project u r) R stock.n = (6696*(r:ℝ)) * Direct.score q R
  simp only [total,← Fin.sum_univ_eq_sum_range,Fin.isLt,dite_eq_left,he,project_term,
    ← Finset.mul_sum,Direct.score]

end Tilt
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
