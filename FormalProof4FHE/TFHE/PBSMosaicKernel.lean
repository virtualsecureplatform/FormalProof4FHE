module
public import FormalProof4FHE.TFHE.PBSMosaicLip
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Mosaic
open Double Triple.Dormant Fiber

def dot (x y : Z) := ∑ u : Z, pulse (u-x) * pulse (u-y)

theorem dot_nonneg (x y : Z) : 0 ≤ dot x y :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (pulse_nonneg _) (pulse_nonneg _)

theorem translation (x : Z) (f : Z → ℝ) : (∑ u : Z, f (u-x)) = ∑ u : Z, f u :=
  (Equiv.subRight x).sum_comp f

theorem balance (x y : Z) :
    (∑ u : Z, (pulse (u-x) - pulse (u-y))^2) = 2 * (6868872576 - dot x y) := by
  simp only [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,mul_assoc,
    ←Finset.mul_sum,translation x (fun v => pulse v ^ 2),
    translation y (fun v => pulse v ^ 2),area,dot]
  ring

theorem low (x y : Z) (h : near 64 (x-y)) : 6859697536 ≤ dot x y := by
  have ht (u : Z) : (pulse (u-x) - pulse (u-y))^2 ≤ 4096 * flag (live (u-y)) := by
    rw [←neg_sq,neg_sub]
    apply lip
    rwa [show u-y-(u-x) = x-y by abel]
  have hu := Finset.sum_le_sum (s := Finset.univ) fun u _ => ht u
  rw [balance,←Finset.mul_sum,translation y (fun v => flag (live v))] at hu
  linarith only [hu,width]

theorem far (x y u : Z) (h : ¬ near 4351 (x-y)) :
    pulse (u-x) * pulse (u-y) = 0 := by
  by_cases hx : height (u-x).val = 0
  · simp [pulse,hx]
  by_cases hy : height (u-y).val = 0
  · simp [pulse,hy]
  refine False.elim (h ⟨((u-y).val:ℤ)-(u-x).val,?_,?_⟩)
  · unfold height at hx hy
    rw [abs_le]
    omega
  simp only [Int.cast_sub,Int.cast_natCast,Fin.cast_val_eq_self]
  abel

theorem high (x y : Z) : dot x y ≤ 6868872576 * flag (near 4351 (x-y)) := by
  by_cases h : near 4351 (x-y)
  · rw [flag_true h,mul_one]
    have hh := Finset.sum_nonneg (s := Finset.univ) fun u => fun _ =>
      sq_nonneg (pulse (u-x) - pulse (u-y))
    rw [balance] at hh
    linarith only [hh]
  simp only [dot,far x y _ h,Finset.sum_const_zero,flag_false h,mul_zero,le_refl]
end Circuit.Mosaic
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
