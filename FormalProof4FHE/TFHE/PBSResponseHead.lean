module
public import FormalProof4FHE.TFHE.PBSResponseGrid
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Response
open Triple.Dormant
open Merge (Key Frame state advanceState result good)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool)
local notation "μ" => Merge.keys rows
local notation "ν" => inputLaw rows 1
variable (d : ℕ) (k : Fixed) (z : Frame)

theorem no_bias : bias t d k z 0 = 0 := by
  simp [bias,future,reached,Window.visits,Backward.danger,Backward.reach]

theorem zero : excess rows t d 0 = 0 := by
  simp [excess,mean,no_bias]

theorem missed (j : ℕ) :
    max (bias t d k z j) 0 ≤
      𝔼 W, flag (Backward.move (advanceState t) (Backward.bad t d) (Backward.allowed t d)
        (Backward.danger t d j) (attach k W) z) := by
  refine max_le ?_ (Finset.expect_nonneg fun _ _ => flag_nonneg _)
  rw [residual]
  refine le_trans (sub_le_self _ (Finset.sum_nonneg fun y _ => mul_nonneg (nonneg t d k z y)
    (Finset.expect_nonneg fun _ _ => flag_nonneg _))) ?_
  refine Finset.expect_le_expect fun W _ => ?_
  by_cases h : keep t d k z (successor t k z W)
  · rw [flag_true h,one_mul]
    exact monoFlag fun hh => ⟨((keep_iff _ _ _ _ _).mp h).2,hh⟩
  rw [flag_false h,zero_mul]
  exact flag_nonneg _

theorem after_step (j : ℕ) :
    excess rows t d j ≤
      Backward.mass μ (Backward.move (advanceState t) (Backward.bad t d)
        (Backward.allowed t d) (Backward.danger t d j)) := by
  rw [Backward.from_keys]
  refine le_trans ?_ (average rows (fun z a => Backward.move (advanceState t)
    (Backward.bad t d) (Backward.allowed t d) (Backward.danger t d j) a z)).le
  exact mean_le rows fun k => Finset.expect_le_expect fun z _ => missed t d k z j

theorem one_bound :
    excess rows t d 1 ≤ Backward.level rows t d 1 := by
  refine (after_step rows t d 1).trans ?_
  simp only [Backward.level,Backward.layer,Backward.danger,Backward.reach,
    and_false,or_false,le_refl]
end Circuit.Response
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
