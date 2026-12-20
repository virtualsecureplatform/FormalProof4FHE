module
public import FormalProof4FHE.TFHE.PBSMosaicArea
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Mosaic
open Double Triple.Dormant Fiber

def live (x : Z) := 30528 ≤ x.val ∧ x.val < 35008

theorem width : (∑ x : Z, flag (live x)) ≤ 4480 := by
  let P (u : Fin 4480) (x : Z) := x.val = 30528 + u.val
  have hu (u : Fin 4480) (x y : Z) (h : P u x) (k : P u y) : x = y :=
    Fin.ext (h.trans k.symm)
  have hs := Four.sum_bound P (fun u => Five.unique_bound _ (hu u))
  have he : (𝔼 x, flag (live x)) ≤ ((Fintype.card (Fin 4480):ℝ) * (1 / Fintype.card Z)) := by
    refine le_trans ?_ hs
    exact Finset.expect_le_expect fun x _ => monoFlag fun h =>
      ⟨⟨x.val-30528,by have := h.2;omega⟩,(Nat.add_sub_of_le h.1).symm⟩
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin,Fintype.card_fin] at he
  norm_num at he
  linarith only [he]

theorem distance (x y : Z) (h : near 64 (x-y)) :
    height x.val ≤ height y.val + 64 ∧ height y.val ≤ height x.val + 64 ∧
      (¬live x → height x.val = height y.val) := by
  obtain ⟨e,he,hs⟩ := h
  have hv := congrArg Fin.val hs
  rw [Fin.val_sub,Fin.val_intCast] at hv
  rw [abs_le] at he
  unfold height live
  omega

theorem lip (x y : Z) (h : near 64 (x-y)) :
    (pulse x - pulse y)^2 ≤ 4096 * flag (live x) := by
  obtain ⟨h₁,h₂,h₃⟩ := distance x y h
  by_cases hx : live x
  · rw [flag_true hx,mul_one]
    have ha : pulse x ≤ pulse y + 64 := by unfold pulse;exact_mod_cast h₁
    have hb : pulse y ≤ pulse x + 64 := by unfold pulse;exact_mod_cast h₂
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  rw [flag_false hx,mul_zero,pulse,pulse,h₃ hx,sub_self]
  norm_num
end Circuit.Mosaic
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
