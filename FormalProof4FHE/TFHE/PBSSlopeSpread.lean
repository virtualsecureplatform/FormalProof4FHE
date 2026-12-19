module
public import FormalProof4FHE.TFHE.PBSSlopeSchur
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Slope
open Double Triple.Dormant Fiber Smooth Rectangle
variable {α : Type} [Fintype α]
set_option exponentiation.threshold 8192

def allowance (x x' : Space) :=
  𝔼 d, 𝔼 e, table (x + widen d) (x' + widen e)

theorem allowance_nonneg (x x' : Space) : 0 ≤ allowance x x' :=
  Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => table_nonneg _ _

theorem billed (f : α → Space) :
    (𝔼 u, 𝔼 v, allowance (f u) (f v)) ≤ norm2 f * (1/2^1927) := by
  refine le_trans (le_of_eq ?_) (schur (density f))
  simp only [← Finset.mul_expect]
  rw [density,Smooth.change (blur f) (fun u => 𝔼 v, weight (blur f) v * table u v)]
  simp only [Smooth.change]
  rw [← Finset.univ_product_univ,Finset.expect_product]
  apply Finset.expect_congr rfl
  intro u _
  unfold allowance
  rw [Finset.expect_comm]
  simp only [Finset.expect_product,blur]

theorem average (F : RingTape → α → Space) (h : Light F) :
    (𝔼 R, 𝔼 u, 𝔼 v, allowance (F R u) (F R v)) ≤ 1/2^1911 := by
  refine (Finset.expect_le_expect fun R _ => billed (F R)).trans ?_
  rw [← Finset.expect_mul]
  exact (mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ 1/2^1927)).trans (by norm_num)

/-- The test on the shared neighbor may be chosen using both fixed
operands. Any two of its successes must give a rectangle. -/
theorem fixed (x x' : Space) (P : Space → Prop)
    (h : ∀ y w, P y → P w → rect x x' y w) :
    (𝔼 v, flag (∃ y e, P y ∧ y + widen e = v)) ≤ allowance x x' := by
  by_cases hp : ∃ y, P y
  · obtain ⟨w,hw⟩ := hp
    apply Finset.le_expect Finset.univ_nonempty
    intro d _
    apply Finset.le_expect Finset.univ_nonempty
    intro d' _
    refine le_trans ?_ (per_table x x' w _ _)
    refine Finset.expect_le_expect fun v _ => monoFlag ?_
    rintro ⟨y,e,hy,rfl⟩ i
    exact match_word x x' y w d d' e (h _ _ hy hw) i
  simp only [not_exists.mp hp _,false_and,exists_const_iff,and_false,flag_false not_false,Fintype.expect_const]
  exact allowance_nonneg _ _
end Circuit.Slope
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
