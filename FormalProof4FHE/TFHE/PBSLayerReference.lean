module
public import FormalProof4FHE.TFHE.PBSLayerAngle
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Layer
open Double Triple.Dormant

abbrev Vectors := Vector × Vector
variable {n : ℕ}

theorem reverse_three {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℝ) :
    (𝔼 x, 𝔼 y, 𝔼 z, f x y z) = 𝔼 z, 𝔼 y, 𝔼 x, f x y z := by
  have h (x : α) := Finset.expect_comm Finset.univ Finset.univ (f x)
  simp only [h]
  rw [Finset.expect_comm]
  exact Finset.expect_congr rfl fun _ _ => Finset.expect_comm _ _ _

def cost : ℝ := 2050/2^80 + 3/2^80

/-- The input event is paid before the union over pairs of starting
cells. The same ring table occurs in both paths at every cell. -/
theorem reference_cost (bad : MasksIn n → RingTape → SwitchMasks → Prop)
    (A : MasksIn n → Prop) (L : PairIndex → Vectors → RingTape → MasksIn n → Prop)
    (ha : (𝔼 m, flag (A m)) ≤ 3/2^80)
    (hl : ∀ z, (𝔼 v, 𝔼 R, 𝔼 m, flag (L z v R m)) ≤ cost)
    (hd : ∀ m, ¬ A m → ∀ R, (𝔼 W, flag (bad m R W)) ≤
      𝔼 v, flag (∃ z, L z v R m)) :
    (𝔼 m, 𝔼 R, 𝔼 W, flag (bad m R W)) ≤ 17/2^51 := by
  refine le_trans (b := 𝔼 m, (flag (A m) + 𝔼 R, 𝔼 v, flag (∃ z, L z v R m))) ?_ ?_
  · apply Finset.expect_le_expect
    intro m _
    by_cases h : A m
    · rw [flag_true h]
      refine le_trans ?_ (le_add_of_nonneg_right
        (Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => flag_nonneg _))
      exact Finset.expect_le Finset.univ_nonempty fun _ _ =>
        Finset.expect_le Finset.univ_nonempty fun _ _ => by unfold flag; split <;> norm_num
    exact (Finset.expect_le_expect fun R _ => hd m h R).trans
      (le_add_of_nonneg_left (flag_nonneg _))
  rw [Finset.expect_add_distrib,reverse_three]
  have hh : (𝔼 v, 𝔼 R, 𝔼 m, flag (∃ z, L z v R m)) ≤ Fintype.card PairIndex * cost := by
    refine le_trans (Finset.expect_le_expect fun _ _ => Finset.expect_le_expect fun _ _ =>
      Finset.expect_le_expect fun _ _ => union_flags _) ?_
    simp only [Finset.expect_sum_comm]
    refine (Finset.sum_le_sum (fun z _ => hl z)).trans ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact (add_le_add ha hh).trans (by norm_num [PairIndex,cost,Fintype.card_prod])

variable (s : Setup stock) (bits : Fin n → Bool) (e : Fin n → Word)
  (t : Twiddles) (r : RowWords) (p q : Duo n)

def both (z : PairIndex) (v : Vectors) (R : RingTape) (m : MasksIn n) :=
  pairLoss (first s bits e p m) (first s bits e q m) (parent s t r v.1 v.2 z.1 z.2 R)

theorem both_bound (h : ¬ same p q) (z : PairIndex) :
    (𝔼 v, 𝔼 R, 𝔼 m, flag (both s bits e t r p q z v R m)) ≤ cost := by
  refine le_trans (Finset.expect_le_expect fun _ _ => Finset.expect_le_expect fun _ _ =>
    pair_loss_bound s bits e p q h _) ?_
  simp only [Finset.expect_add_distrib,Fintype.expect_const]
  exact add_le_add_left (pair_vector s t r z) _

def one (a : Fin n) (z : PairIndex) (v : Vectors) (R : RingTape) (m : MasksIn n) :=
  mixedLoss (first s bits e p m) (mixed s bits e a (output s t r v.2 z.2 R) m)

theorem one_bound (a : Fin n) (z : PairIndex) :
    (𝔼 v, 𝔼 R, 𝔼 m, flag (one s bits e t r p a z v R m)) ≤ cost := by
  exact Finset.expect_le Finset.univ_nonempty fun _ _ =>
    Finset.expect_le Finset.univ_nonempty fun _ _ =>
    (mixed_loss_bound s bits e p a _).trans (by norm_num [cost])

def repeated (z : PairIndex) (v : Vectors) (R : RingTape) (m : MasksIn n) :=
  ¬ active (Double.result s t r v.1 z.1 R) ∨
    base s bits e p m = probe (Double.result s t r v.1 z.1 R)

theorem repeated_bound (z : PairIndex) :
    (𝔼 v, 𝔼 R, 𝔼 m, flag (repeated s bits e t r p z v R m)) ≤ cost := by
  let P := fun v R => ¬ active (Double.result s t r v z.1 R)
  have hm (v : Vectors) (R : RingTape) :
      (𝔼 m, flag (repeated s bits e t r p z v R m)) ≤ flag (P v.1 R) + 1/2^80 :=
    two (show (𝔼 _ : MasksIn n, flag (P v.1 R)) ≤ _ from (Fintype.expect_const _).le)
      (mobile_bound _ (mobile_base s bits e p) _)
  refine le_trans (Finset.expect_le_expect fun _ _ => Finset.expect_le_expect fun _ _ => hm _ _) ?_
  rw [← Finset.univ_product_univ,Finset.expect_product]
  simp only [Finset.expect_add_distrib,Fintype.expect_const]
  exact (add_le_add_left (repeated_angle s t r z.1) _).trans (by norm_num [cost])

end Circuit.Layer
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
