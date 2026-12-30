module
public import FormalProof4FHE.HasteBoots.HayateSwitchTensor

@[expose] public section
/-! Folding a tensor multiplies its scale by the interpolated high factors and leaves its low factors unchanged. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open Plan

structure Tensor (m : ℕ) (E : Type) where
  scale : E
  factors : Fin m → Bool → E

namespace Tensor
variable {E : Type} [Field E] {m d k : ℕ}


def value (u : Tensor m E) (j : ℕ) :=
  u.scale * ∏ i, u.factors i (j.testBit i.val)

def shrink (u : Tensor (m+d) E) (γ : Fin d → E) : Tensor m E :=
  ⟨u.scale * contract γ (fun i => u.factors (Fin.natAdd m i)),
    fun i => u.factors (Fin.castAdd d i)⟩

def restrict {n : ℕ} (u : Tensor n E) (len : n = m+d) (γ : Fin d → E) : Tensor m E :=
  shrink (len ▸ u) γ

def rescale (x : E) (u : Tensor m E) : Tensor m E := ⟨x * u.scale,u.factors⟩

theorem value_rescale (x : E) (u : Tensor m E) (j : ℕ) :
    (rescale x u).value j = x * u.value j := by simp [rescale,value,mul_assoc]

theorem parts (u : Tensor (m+d) E) (j : ℕ) (r : Bits d) (x : ℕ)
    (lo : ∀ i : Fin m, x.testBit i.val = j.testBit i.val)
    (hi : ∀ i : Fin d, x.testBit (m+i.val) = r i) :
    u.value x = u.scale * (∏ i : Fin m, u.factors (Fin.castAdd d i) (j.testBit i.val)) *
      ∏ i : Fin d, u.factors (Fin.natAdd m i) (r i) := by
  rw [value,Fin.prod_univ_add,← mul_assoc]
  simp only [Fin.val_castAdd,Fin.val_natAdd,lo,hi]

theorem fold_entry {n : ℕ} (u : Tensor n E) (len : n = m+d)
    (γ : Fin d → E) (j : ℕ) (x : Bits d → ℕ)
    (lo : ∀ r, ∀ i : Fin m, (x r).testBit i.val = j.testBit i.val)
    (hi : ∀ r, ∀ i : Fin d, (x r).testBit (m+i.val) = r i) :
    combine γ (fun r => u.value (x r)) = (u.restrict len γ).value j := by
  subst n
  let g := fun (i : Fin d) => u.factors (Fin.natAdd m i)
  let c := u.scale * ∏ i : Fin m, u.factors (Fin.castAdd d i) (j.testBit i.val)
  calc
    _ = c * combine γ (fun r => ∏ i, g i (r i)) := by
      rw [combine,combine,mul_sum]
      refine sum_congr rfl fun r _ => ?_
      rw [parts u j r _ (lo r) (hi r)]
      exact mul_left_comm _ _ _
    _ = _ := by
      rw [contract_eq]
      change c * contract γ g = (u.scale * contract γ g) * _
      exact mul_right_comm _ _ _

theorem fold_plan {p q : Plan E} (h : p.k = 2^q.d * q.k) (cap : q.k = 2^q.m)
    (len : p.m = q.m+q.d) (u : Tensor p.m E) (γ : Fin q.d → E) (j : q.Input) :
    collapse γ (split (rowMajor p q h) (fun i => u.value i.val)) j =
      (u.restrict len γ).value j.val := by
  rw [collapse_eq]
  exact fold_entry u len γ j.val (fun r => ((rowMajor p q h).symm (r,j)).val)
    (fun r => split_test_low h cap r j) (fun r => split_test_high h cap r j)

end Tensor


end
end FormalProof4FHE.HasteBoots.HayateSwitch
