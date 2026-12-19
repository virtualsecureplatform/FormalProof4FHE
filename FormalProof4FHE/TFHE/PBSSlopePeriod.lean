module
public import FormalProof4FHE.TFHE.PBSSlopeDigits
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Slope
open Double Triple.Dormant Fiber Smooth Rectangle
theorem step (n : ℕ) (t d : ℤ) (h : -3 ≤ d ∧ d ≤ 3) :
    choices false d * height n t ≤ height (n+1) (d + 4*t) := by
  have h₀ := adjacent n (t-1)
  rw [sub_add_cancel] at h₀
  have h₁ := adjacent n t
  rw [height]
  obtain ⟨hl,hu⟩ := h
  interval_cases d <;> norm_num [choices,Int.add_mul_ediv_left,Int.add_mul_emod_self_left,
    show -1+t = t-1 by omega] <;>
    omega

theorem congruent (n : ℕ) (a b : ℤ) (h : a ≡ b [ZMOD 4^(n+1)]) :
    height n a = height n b := by
  induction n generalizing a b with
  | zero =>
    have h₁ : a%4 = b%4 := h
    simp only [height,choices,h₁,ite_true]
  | succ n ih =>
    rw [pow_succ _ (n+1)] at h
    obtain ⟨k,hk⟩ := Int.modEq_iff_add_fac.mp h
    rw [show (4:ℤ)^(n+1) * 4 * k = 4 * (4^(n+1)*k) by ring] at hk
    have he : a%4 = b%4 := by omega
    have hd : a/4 ≡ b/4 [ZMOD 4^(n+1)] := by
      apply Int.modEq_iff_add_fac.mpr
      exact ⟨k,by omega⟩
    rw [height,height,he,ih _ _ hd,ih _ _ (hd.add_right 1)]

theorem block (n : ℕ) (t : ℕ) :
    3 * (height (n+1) (↑(t*4:ℕ)) + height (n+1) (↑(t*4+1:ℕ)) +
      height (n+1) (↑(t*4+2:ℕ)) + height (n+1) (↑(t*4+3:ℕ))) ≤
        20 * height n t + 8 * height n (t+1:ℤ) := by
  have he := adjacent n t
  simp only [height,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  norm_num [Int.mul_add_ediv_right,Int.mul_add_emod_self_right]
  omega
end Circuit.Slope
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
