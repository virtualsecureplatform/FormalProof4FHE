module
public import FormalProof4FHE.TFHE.PBSSignedGrid
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Signed
open Double Triple.Dormant Fiber
set_option exponentiation.threshold 8192

theorem rare (f : RoundIdx → RingTape → Prop)
    (h : ∀ i R, (𝔼 W, flag (f i (Function.update R i W))) ≤ 1/2^5121) :
    (𝔼 R, flag (∃ i, f i R)) ≤ 1/2^5111 := by
  refine (Four.sum_bound f (b := 1/2^5121) ?_).trans ?_
  · intro i
    rw [refresh _ i]
    exact Finset.expect_le Finset.univ_nonempty fun R _ => h i R
  rw [Fintype.card_fin,show stock.n = 630 by rfl]
  norm_num

theorem tight_bound {α : Type} [Fintype α] [Nonempty α] {f : α → Poly} (h : Spreads f) :
    (𝔼 a, flag (Fiber.tight (f a))) ≤ 1/2^5121 := by
  refine le_trans ?_ (Signed.grid_bound h false)
  apply Finset.expect_le_expect
  intro a _
  apply monoFlag
  intro ha i
  exact (ha (ix i)).of_eq (by simp [factor]) (by decide)

variable (p q : Trial) (m : ℤ)
theorem collision_bound (hm : m % 2048 ≠ 0) :
    (𝔼 R, flag (∃ i, Fiber.collision p m i R)) ≤ 1/2^5111 := by
  apply Signed.rare
  intro i R
  simp only [Fiber.collision,Trial.state_resample,Trial.state_update _ _ _ _ le_rfl]
  by_cases h : Live p.addr i (p.state R i.val)
  · simp only [h,true_and]
    exact Signed.tight_bound (spread_diff p m i _ h hm)
  simp only [h,false_and,flag_false not_false,Fintype.expect_const]
  norm_num

variable (hk : p.addr.key = q.addr.key)
include hk
theorem identical_bound (k : RoundIdx) (hs : p.started k.val) (hm : mismatch p q k) :
    (𝔼 T, flag (identical p q T stock.n)) ≤ 1/2^5111 := by
  let d := angle p.addr k - angle q.addr k
  refine le_trans ?_ (Signed.collision_bound p d hm)
  apply Finset.expect_le_expect
  intro T _
  apply monoFlag
  intro hc
  apply Fiber.last_live p d T k.val k.isLt.le hs
  have h (j : Index) : small 22000 ((p.state T k.val false + -(q.state T k.val false)) j) := by
    have hi : k.val < 630 := k.isLt
    rw [← sub_eq_add_neg]
    exact (diff_small p q T hk k.val k.isLt.le (fun i h => hc i (h.trans k.isLt)) j).of_eq
      (Int.ModEq.refl _) (by omega)
  intro j
  exact gap_small _ _ _ _ h (equal_diff p q k _ _ (hc k k.isLt)) j


end Circuit.Signed
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
