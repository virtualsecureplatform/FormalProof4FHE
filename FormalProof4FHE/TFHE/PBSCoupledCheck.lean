module
public import FormalProof4FHE.TFHE.PBSCoupledTail
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Coupled
open Triple.Dormant Energy

structure Certificate where
  limits : Limits
  bits : ℕ

def residual (d : ℕ) : ℚ := 1/(d:ℚ) - stock.n * (joint.units:ℚ) / 2^32

def body (l : Limits) : ℚ := (l.low:ℚ) * 8192 / 2^32

def maskCost (l : Limits) : ℚ := l.low * (l.high:ℚ) * (444/1000000)

def minimum (l : Limits) : ℚ :=
  8192 * (residual l.d - body l) - stock.bkSD^2 * 8192^2 * Aggregate.bound / 2 -
    (maskCost l + 1/2) / 2

def accepts (q : Certificate) : Prop :=
  (q.bits:ℚ) * logTwoUpper ≤ minimum q.limits

def probability (q : Certificate) : ℝ := 331/2^54 + 511 * (2/2^q.bits)

theorem positive_cost (q : Certificate) : 0 ≤ probability q := by unfold probability;positivity

theorem min_le (q : Certificate) (h : accepts q) :
    (q.bits:ℝ) * Real.log 2 ≤ (minimum q.limits:ℝ) := by
  have hh := (Rat.cast_le (K := ℝ)).mpr h
  rw [Rat.cast_mul,Rat.cast_natCast] at hh
  have hl : Real.log 2 ≤ (logTwoUpper:ℝ) := Real.log_two_lt_d9.le.trans (by norm_num [logTwoUpper])
  exact (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)).trans hh

theorem threshold (q : Certificate) (h : accepts q) {r z a v e b : ℝ}
    (hu : (residual q.limits.d:ℝ) ≤ r + z)
    (hz : z ≤ (body q.limits:ℝ) + a/16384)
    (he : e ≤ (maskCost q.limits:ℝ))
    (hv : v ≤ (Aggregate.bound:ℝ))
    (hb : b = 8192*r - (stock.bkSD:ℝ)^2 * 8192^2 * v/2) :
    q.bits * Real.log 2 ≤ b + (a - e - 1/2)/2 := by
  have hh := min_le q h
  unfold minimum at hh
  push_cast at hh
  rw [hb]
  linarith only [hh,hu,hz,he,
    mul_le_mul_of_nonneg_left hv (sq_nonneg (stock.bkSD:ℝ))]

def band1 : Certificate := ⟨⟨342,611,55⟩,56⟩
def band2 : Certificate := ⟨⟨354,626,55⟩,51⟩
def band3 : Certificate := ⟨⟨365,640,55⟩,47⟩
def band4 : Certificate := ⟨⟨376,654,55⟩,43⟩
def band5 : Certificate := ⟨⟨390,671,55⟩,38⟩
def band6 : Certificate := ⟨⟨409,694,55⟩,30⟩

theorem accepted55 :
    accepts band1 ∧ accepts band2 ∧ accepts band3 ∧ accepts band4 ∧ accepts band5 ∧ accepts band6 := by
  unfold accepts
  decide +kernel

theorem costs55 :
    probability band1 + probability band2 * (1/2^5) + probability band3 * (1/2^9) +
      probability band4 * (1/2^14) + probability band5 * (1/2^20) +
      probability band6 * (1/2^29) ≤ 84/2^50 := by
  norm_num [probability,band1,band2,band3,band4,band5,band6]

end Coupled
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
