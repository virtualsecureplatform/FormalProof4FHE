module
public import FormalProof4FHE.TFHE.PBSDoubleViewCompare
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.DoubleView
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Slope (heavy)
variable {α β : Type} [Fintype α] [Fintype β]
variable (G : Cell → RingTape → α → Space) (H : Cell → RingTape → β → Space)
variable (t : ℕ) (R : RingTape)

def good (i : Cell) (x : α) := ¬heavy G t R (G i R x)

def lifted (P : Space → Space → Prop) (y z : Space) :=
  ∃ a b e f, P a b ∧ a+widen e = y ∧ b+widen f = z

/-- Truncate each of two sources with the same fixed ring tape. -/
theorem lift (P : Space → Space → Prop) :
    (∑ i, 𝔼 x, ∑ j, 𝔼 y,
       flag (good G t R i x ∧ good H t R j y ∧ P (G i R x) (H j R y))) ≤
      (2^(t+1))^2 * (𝔼 u, 𝔼 v, flag (lifted P u v)) := by
  let V := fun a z => Slope.image (P a) z
  have hi (i x) : (∑ j, 𝔼 y,
      flag (good G t R i x ∧ good H t R j y ∧ P (G i R x) (H j R y))) ≤
      2^(t+1) * 𝔼 v, flag (good G t R i x ∧ V (G i R x) v) := by
    by_cases h : good G t R i x
    · simp only [h,true_and]
      exact Slope.truncate H t R (P (G i R x))
    simp [h]
  refine (Finset.sum_le_sum fun i _ => Finset.expect_le_expect fun x _ => hi i x).trans ?_
  simp only [←Finset.mul_expect,←Finset.mul_sum]
  rw [sq,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have he : (∑ i, 𝔼 x, 𝔼 v, flag (good G t R i x ∧ V (G i R x) v)) =
      𝔼 v, ∑ i, 𝔼 x, flag (good G t R i x ∧ V (G i R x) v) := by
    rw [Finset.expect_sum_comm]
    exact Finset.sum_congr rfl fun _ _ => by rw [Finset.expect_comm]
  rw [he,Finset.expect_comm (f := fun u v => flag (lifted P u v)),Finset.mul_expect]
  refine Finset.expect_le_expect fun v _ => ?_
  refine (Slope.truncate G t R (fun a => V a v)).trans (mul_le_mul_of_nonneg_left
    (Finset.expect_le_expect fun u _ => monoFlag ?_) (by positivity))
  rintro ⟨a,e,⟨b,f,hb,hf⟩,he⟩
  exact ⟨a,b,e,f,hb,he,hf⟩

theorem enlarged (x x' : Space) :
    (𝔼 u, 𝔼 v, flag (lifted (rect x x') u v)) ≤ allowance x x' := by
  apply Finset.le_expect Finset.univ_nonempty
  intro d _
  apply Finset.le_expect Finset.univ_nonempty
  intro d' _
  rw [table,←Finset.univ_product_univ,Finset.expect_product]
  refine Finset.expect_le_expect fun u _ => Finset.expect_le_expect fun v _ => monoFlag ?_
  rintro ⟨a,b,e,f,h,rfl,rfl⟩
  exact Rectangle.cover x x' a b h d d' e f
end Circuit.DoubleView
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
