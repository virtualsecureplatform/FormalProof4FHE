module
public import FormalProof4FHE.TFHE.PBSHalfWaveRows
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.HalfWave
open Triple.Dormant Transcript Harmonic
variable {n : ℕ}
open scoped Classical

local notation "r₀" => (⟨0,by decide⟩ : Fin stock.ksRows)
local notation "s₀" => (⟨0,by decide⟩ : Fin (halfStep stock.ksBits))
def label (k : Tuple 13) (i : Suffix) := ∑ j, if takes j i then k j else 0

theorem row (j : Fin 13) (d : Direction) :
    requests tape d j = -∑ i, if takes j i then d i r₀ s₀ else 0 := by
  rw [requests,coeff]
  apply congrArg Neg.neg
  refine Finset.sum_congr rfl fun i _ => ?_
  change (∑ r : Fin stock.ksRows, (digitSign (Direct.digit i r (tape j)) : Z) *
    (if h : slot (Direct.digit i r (tape j)) < halfStep stock.ksBits then
      d i r ⟨slot (Direct.digit i r (tape j)),h⟩ else 0)) = _
  rw [Finset.sum_eq_single r₀]
  · simp only [digit_at,and_true]
    by_cases h : takes j i <;> simp [h,digitSign,slot]
    rfl
  · intro r _ hr
    have hn : r.val ≠ 0 := fun e => hr (Fin.ext e)
    simp [digit_at,hn,digitSign]
  simp

theorem pair (k : Tuple 13) (d : Direction) :
    Harmonic.dot k (requests tape d) = -∑ i, label k i * d i r₀ s₀ := by
  simp only [Harmonic.dot,row,mul_neg,Finset.sum_neg_distrib,Finset.mul_sum,
    label,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_ite,ite_mul,mul_zero,zero_mul]

theorem equation (k : Tuple 13) :
    (∀ d, Harmonic.dot k (requests tape d) = 0) ↔ ∀ i, label k i = 0 := by
  constructor
  · intro h i
    have he := h (fun l _ _ => if l = i then 1 else 0)
    simpa [pair,mul_ite] using he
  intro h d
  simp [pair,h]
end Circuit.HalfWave
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
