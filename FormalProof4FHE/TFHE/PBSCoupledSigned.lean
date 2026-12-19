module
public import FormalProof4FHE.TFHE.PBSCoupledWeights
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Coupled
open Triple.Dormant Energy

variable (p : Trial) (R : RingTape)
theorem exp_le {l : Limits} (h : FitsKey l p.s) :
    (∑ i, exponent (p.weights i)) ≤ (maskCost l:ℝ) := by
  rw [Trial.exponent_sum]
  unfold maskCost
  push_cast
  gcongr
  · exact h.low
  · exact h.high

theorem proj_le {l : Limits} (h : FitsKey l p.s) :
    |Direct.score p R - p.actual p.weights R/16384| ≤ (body l:ℝ) := by
  rw [Direct.score,Trial.sum_all,add_sub_cancel_right]
  have hl : (lowWeight p.s.key:ℝ) ≤ l.low := by exact_mod_cast h.low
  refine (p.body_bound R).trans ?_
  unfold body
  push_cast
  linarith

theorem actual_neg (w : RoundIdx → Poly) : p.actual (-w) R = -p.actual w R := by
  simp only [Trial.actual,Trial.valueAt,Pi.neg_apply,Primitive.score,Int.cast_neg,neg_mul,
    neg_div,Finset.sum_neg_distrib]


open scoped ENNReal
variable (s : Setup stock) (t : Twiddles) (c : ℤ) (lut : LUT)
variable (q : Certificate) (x : Tape stock)
local notation "P" => attempt s t c lut (words x)
local notation "W" => Trial.weights (attempt s t c lut 0)

theorem signed (hs : stable s c) (hq : accepts q) (hl : FitsKey q.limits s)
    (hh : ¬ Aggregate.heavy P R) (hc : (P).clean R stock.n)
    (h : (residual q.limits.d:ℝ) ≤ |brValue P R x + Direct.score P R|) :
    high s t c lut W 8192 q.bits R x ∨ high s t c lut (-W) (-8192) q.bits R x := by
  have hu : FitsKey q.limits (P).s := hl
  have he := exp_le P hu
  have hp := proj_le P R hu
  have hv := Aggregate.bounded (withRing s R) t c lut x hh
  have hw := fixed_weights s t c lut hs (words x)
  rw [hw] at he hp
  rcases le_abs.mp h with h|h
  · left
    exact ⟨hc,threshold q hq h (by linarith only [(abs_le.mp hp).2]) he hv rfl⟩
  right
  refine ⟨hc,?_⟩
  rw [actual_neg]
  have hu : (residual q.limits.d:ℝ) ≤ -brValue P R x + -Direct.score P R := by linarith
  have hm : (∑ i, exponent ((-W) i)) ≤ (maskCost q.limits:ℝ) := by simpa [exponent] using he
  refine threshold q hq hu (by linarith only [(abs_le.mp hp).1]) hm hv ?_
  change -8192 * brValue P R x - (stock.bkSD:ℝ)^2 * (-8192:ℝ)^2 * _ / 2 = _
  ring

end Coupled
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
