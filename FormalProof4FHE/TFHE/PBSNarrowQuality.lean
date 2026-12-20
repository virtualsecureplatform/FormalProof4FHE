module
public import FormalProof4FHE.TFHE.PBSNarrowFixed
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Narrow
open Double Triple.Dormant Fiber Smooth
open Rectangle (Light)
open Exposure (Supplies)
open Signed (Fingerprint)
open Folded (Entries price)
set_option exponentiation.threshold 8192
variable {α : Type} [Fintype α] (F : RingTape → α → Space)

/-- The three properties of an individual comparison distribution
needed for the graph calculation. -/
structure Quality : Prop where
  fine : Fine F
  light : (𝔼 R, norm2 (F R)) ≤ 2^4
  lists : ∀ (m : ℕ) (reuse : Bool) (a : RingTape → Cipher)
    (T : RingTape → Entries m → Fingerprint),
    (𝔼 R, 𝔼 u, flag (∃ i, Leaf.report reuse (a R) (F R u) = T R i)) ≤
      (AngleCount.discount:ℝ) * price m / 2048

theorem output (s : Setup stock) (t : Twiddles) (r : RowWords) (i : Fin 2048) :
    Quality (sample s t r i) := by
  refine ⟨boot _ _ _ _,AngleCount.light _ _ _ _,?_⟩
  intro m reuse a T
  simp only [sample,Leaf.report_eq]
  exact AngleCount.mark_cell s t r reuse a i T (Folded.positive _).le (Folded.capacity _)

theorem uniform_light : (𝔼 _ : RingTape, norm2 (id : Space → Space)) ≤ 2^4 := by
  have hu (x : Space) : density (id : Space → Space) x = 1 := by
    rw [density,Smooth.weight,Rectangle.pair_avg,Finset.expect_comm,Finset.mul_expect]
    have hh (d : Offset) : (𝔼 y, flag (blur (id : Space → Space) (y,d) = x)) =
        𝔼 y, flag (y = x) :=
      Fintype.expect_equiv (Equiv.addRight (widen d)) _ _ fun _ => rfl
    simp only [hh,Fintype.expect_const]
    rw [Fintype.expect_eq_sum_div_card,Finset.sum_eq_single x]
    · rw [flag_true rfl,mul_one_div,div_self]
      exact_mod_cast Fintype.card_ne_zero
    · exact fun _ _ h => flag_false h
    · simp only [Finset.mem_univ,not_true_eq_false,false_implies]
  simp only [norm2,hu,one_pow,Fintype.expect_const]
  norm_num


theorem occupancy (m : ℕ) : Fintype.card (Entries m) * ((1:ℝ)/2^5516) ≤ (AngleCount.discount:ℝ)*price m/2048 := by
  rw [Fintype.card_fin]
  refine (mul_le_mul_of_nonneg_right
    (Nat.floor_le (by unfold Folded.size;positivity : 0 ≤ Folded.size m)) (by positivity)).trans ?_
  have hh : (3/4:ℝ)^(5516-m) ≤ (181/209:ℝ)^(5516-m) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  unfold Folded.size Folded.price AngleCount.discount
  rw [← mul_assoc _ (2^40:ℝ)]
  rw [mul_right_comm,div_eq_mul_inv _ (2048:ℝ),mul_right_comm _ _ (2048:ℝ)⁻¹]
  exact mul_le_mul (by norm_num) hh (by positivity) (by norm_num)

theorem input : Quality (fun _ => (id : Space → Space)) := by
  refine ⟨Narrow.primary,uniform_light,?_⟩
  intro m reuse a T
  apply Finset.expect_le Finset.univ_nonempty
  intro R _
  exact (Four.sum_bound (fun i x => Leaf.report reuse (a R) x = T R i)
    (fun i => Leaf.primary_point reuse (a R) (T R i))).trans (occupancy m)


end Circuit.Narrow
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
