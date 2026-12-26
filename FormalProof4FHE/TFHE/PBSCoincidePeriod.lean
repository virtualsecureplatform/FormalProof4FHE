module
public import FormalProof4FHE.TFHE.PBSCoincideStart
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Coincide
open Triple.Dormant Double Fiber
set_option exponentiation.threshold 18000

theorem rare (f : RoundIdx → RingTape → Prop)
    (h : ∀ i R, (𝔼 W, flag (f i (Function.update R i W))) ≤ 1/2^8192) :
    (𝔼 R, flag (∃ i, f i R)) ≤ 1/2^8182 := by
  refine (Four.sum_bound f (b := 1/2^8192) ?_).trans ?_
  · intro i
    rw [refresh _ i]
    exact Finset.expect_le Finset.univ_nonempty fun R _ => h i R
  rw [Fintype.card_fin,show stock.n = 630 by rfl]
  norm_num

theorem tight {α : Type} [Fintype α] [Nonempty α] {f : α → Poly} (h : Spreads f) :
    (𝔼 a, flag (Fiber.tight (f a))) ≤ 1/2^8192 := by
  refine le_trans ?_ ((Smooth.grid_bound h id Function.injective_id
    (fun _ => 60384) 120769 945 (by decide)).trans ?_)
  · apply Finset.expect_le_expect
    intro a _
    apply monoFlag
    intro hu i
    obtain ⟨e,he,hc⟩ := hu i
    rw [abs_le] at he
    exact ⟨e+60384,by omega,by omega,hc.add_right _⟩
  rw [Fintype.card_fin]
  refine (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 945/33554432) (by norm_num :
    (945:ℝ)/33554432 ≤ 1/256) _).trans ?_
  norm_num

variable (p : Trial)
def periodic (R : RingTape) :=
  ∃ m, Five.offset m % 2048 ≠ 0 ∧ ∃ i, Fiber.collision p (Five.offset m) i R

theorem collision (m : ℤ) (hm : m % 2048 ≠ 0) :
    (𝔼 R, flag (∃ i, Fiber.collision p m i R)) ≤ 1/2^8182 := by
  apply rare
  intro i R
  simp only [Fiber.collision,Trial.state_resample,Trial.state_update _ _ _ _ le_rfl]
  by_cases h : Live p.addr i (p.state R i.val)
  · simp only [h,true_and]
    exact tight (spread_diff p m i _ h hm)
  simp only [h,false_and,flag_false not_false,Fintype.expect_const]
  norm_num

theorem periodic_bound : (𝔼 R, flag (periodic p R)) ≤ 1/2^8169 := by
  refine (Four.sum_bound (fun m R => Five.offset m % 2048 ≠ 0 ∧
    ∃ i, Fiber.collision p (Five.offset m) i R) (b := 1/2^8182) ?_).trans ?_
  · intro m
    by_cases h : Five.offset m % 2048 ≠ 0
    · refine le_trans ?_ (collision p _ h)
      exact Finset.expect_le_expect fun _ _ => monoFlag And.right
    simp only [h,false_and,flag_false not_false,Fintype.expect_const]
    norm_num
  rw [Fintype.card_fin]
  norm_num
end Circuit.Coincide
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
