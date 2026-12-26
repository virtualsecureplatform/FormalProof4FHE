module
public import FormalProof4FHE.TFHE.PBSScreenPrefix
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Harmonic
open Triple.Dormant Transcript
open Complex

/-- The exact character for a 16-bit torus word. All sums are finite. -/
def chi (a : Z) : ℂ := Complex.exp (a.val / (65536 : ℂ) * (2 * Real.pi * I))

theorem unit (a : Z) : ‖chi a‖ = 1 := by
  have he := Complex.norm_exp_ofReal_mul_I ((a.val : ℝ) / 65536 * (2 * Real.pi))
  push_cast at he
  rw [chi,←mul_assoc,he]

theorem zero : chi 0 = 1 := by simp [chi]

theorem primitive (a : Z) : chi a = 1 ↔ a = 0 := by
  refine ⟨fun ha => ?_,fun e => e ▸ zero⟩
  obtain ⟨m,hm⟩ := Complex.exp_eq_one_iff.mp ha
  have hp : (2 * (Real.pi : ℂ) * I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have h₁ := (div_eq_iff (by norm_num : (65536 : ℂ) ≠ 0)).mp (mul_right_cancel₀ hp hm)
  have h₂ : (a.val : ℤ) = m*65536 := by exact_mod_cast h₁
  apply Fin.ext
  rw [Fin.val_zero]
  omega

theorem add (a b : Z) : chi (a+b) = chi a * chi b := by
  have h : a.val + b.val = (a+b).val + (a.val + b.val) / 65536 * 65536 := by
    rw [Fin.val_add,mul_comm (_ / _)]
    exact (Nat.mod_add_div _ 65536).symm
  let p := 2 * (Real.pi : ℂ) * I
  let u := (a.val + b.val) / 65536
  have he : (a.val : ℂ) + b.val = (a+b).val + (u:ℂ)*65536 := by exact_mod_cast h
  have hp : Complex.exp ((u:ℂ)*p) = 1 := by
    simpa only [Int.cast_natCast,p] using exp_int_mul_two_pi_mul_I (u:ℤ)
  unfold chi
  rw [←Complex.exp_add,←add_mul,←add_div,he,add_div,add_mul,
    show (u:ℂ)*65536/65536*p = (u:ℂ)*p by ring,Complex.exp_add,hp,mul_one]
end Circuit.Harmonic
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
