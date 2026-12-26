module
public import FormalProof4FHE.TFHE.PBSCountdownLater
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Countdown
open Triple.Dormant
open Merge (Key Frame)
open Response (attach)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool) (d : ℕ)
variable (k : Response.Fixed) (z : Frame)
local notation "μ" => Merge.keys rows

open Response (push)
abbrev Weights := Response.Fixed → Frame → ℝ

structure Limited (p : Weights) : Prop where
  pos : ∀ a y, 0 ≤ p a y
  total : ∀ a, ∑ y, p a y ≤ 1
  maximum : ∀ a y, p a y ≤ Response.cap

variable (p : Weights)

def shift : Weights := fun a => push t d a (p a)

theorem after (hp : Limited p) : Limited (shift t d p) := by
  constructor
  · intro a y
    unfold shift push
    exact Finset.sum_nonneg fun z _ =>
      mul_nonneg (hp.pos a z) (Response.nonneg t d a z y)
  · intro a
    unfold shift push
    rw [Finset.sum_comm]
    refine le_trans (Finset.sum_le_sum fun z _ => ?_) (hp.total a)
    rw [←Finset.mul_sum]
    exact mul_le_of_le_one_right (hp.pos a z) (Response.row t d a z)
  intro a y
  unfold shift push
  refine (Finset.sum_le_sum fun z _ =>
    mul_le_mul_of_nonneg_left (Response.atom_le t d a z y) (hp.pos a z)).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left Response.cap_pos.le (hp.total a)

theorem local_bound (hp : Limited p) (hd : 42 ≤ d) {e : ℕ} (h : Mixed.witness d e) (j : ℕ) :
    Response.mean rows (fun a => ∑ y, p a y * Response.charge t d a y j) ≤
      Response.limit e := by
  have he (a : Response.Fixed) : (∑ y, p a y * Response.charge t d a y j) ≤
      2786 * (𝔼 y, Response.charge t d a y j) := by
    refine (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right
      (hp.maximum a y) (Finset.expect_nonneg fun _ _ => flag_nonneg _)).trans_eq ?_
    rw [←Finset.mul_sum,Response.cap,Fintype.expect_eq_sum_div_card]
    unfold Response.charge
    ring
  refine (Response.mean_le rows he).trans ?_
  rw [Response.mean_mul]
  exact mul_le_mul_of_nonneg_left ((Response.envelope rows t d j).trans
    (add_le_add (Backward.one rows t hd h) (Merge.quiet_keys rows t))) (by norm_num)

theorem reuse_bound (hp : Limited p) (j : ℕ) :
    Response.mean rows (fun a => ∑ y, p a y * Response.bias t d a y j) ≤
      worst rows t d j := by
  refine Response.mean_le rows fun a => ?_
  refine (Finset.sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans (le_peak t d a y j))
      (hp.pos a y)).trans ?_
  rw [←Finset.sum_mul]
  exact mul_le_of_le_one_left (positive t d a j) (hp.total a)
end Circuit.Countdown
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
