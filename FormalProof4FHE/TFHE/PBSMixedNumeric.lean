module
public import FormalProof4FHE.TFHE.PBSMixedGap
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Mixed
open Triple.Dormant Circuit.Interior
variable (q : Dyadic.Rate) (n d l : ℕ) (p : ℚ) (b : ℕ)

def check : Bool :=
  decide (((b:ℚ)+1)*logTwoUpper ≤ gap q n d l p)

theorem atom_bound (h : check q n d l p b) : atom q n d l p ≤ 1/2^b := by
  have ht := (Rat.cast_le (K := ℝ)).mpr (of_decide_eq_true h :
    ((b:ℚ)+1)*logTwoUpper ≤ gap q n d l p)
  rw [Rat.cast_mul,Rat.cast_add,Rat.cast_natCast,Rat.cast_one,exact_gap] at ht
  have hl : Real.log 2 ≤ (logTwoUpper:ℝ) :=
    Real.log_two_lt_d9.le.trans (by norm_num [logTwoUpper])
  have hh := (mul_le_mul_of_nonneg_left hl (show 0 ≤ (b:ℝ)+1 by positivity)).trans ht
  rw [atom,le_div_iff₀ (by positivity)]
  conv_lhs =>
    lhs
    lhs
    rw [← Real.exp_log (by norm_num : (0:ℝ) < 2)]
  rw [show (2:ℝ)^b = Real.exp (b*Real.log 2) by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2)],
    ← Real.exp_add,← Real.exp_add,Real.exp_le_one_iff]
  linarith only [hh]

structure Cut where
  next : ℕ
  rate : Dyadic.Rate
  energy : ℕ
  addr : ℕ
  plus : ℕ
  minus : ℕ

def Cut.verify (c : Cut) (d : ℕ) : Bool :=
  decide (42 ≤ d ∧ 42 ≤ c.next ∧ c.energy ≤ 222) &&
    Address.check d c.addr && check c.rate c.energy d c.next 0 c.plus &&
    check c.rate c.energy d c.next (5/128) c.minus

def Cut.charge (c : Cut) : ℚ :=
  1/2^c.plus + 1/2^c.minus + (1/2^c.addr)*(1/2^c.energy)

theorem Cut.sound (c : Cut) (h : c.verify d) :
    penalty c.rate c.energy d c.next ≤ c.charge := by
  simp only [Cut.verify,Bool.and_eq_true] at h
  obtain ⟨⟨⟨_,ha⟩,hp⟩,hm⟩ := h
  have hh := atom_bound _ _ _ _ _ _ hm
  rw [Cut.charge]
  push_cast at hh ⊢
  exact add_le_add (add_le_add (by simpa using atom_bound _ _ _ _ _ _ hp) hh)
    (mul_le_mul_of_nonneg_right (Address.checked ha) (by positivity))
end Circuit.Mixed
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
