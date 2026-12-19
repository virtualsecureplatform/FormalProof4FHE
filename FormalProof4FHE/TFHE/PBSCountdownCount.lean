module
public import FormalProof4FHE.TFHE.PBSCountdownWeight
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

def pending (p : Weights) (j : ℕ) :=
  Response.mean rows fun a => ∑ y, p a y * Response.future t d a j y

theorem weighted (hd : 42 ≤ d) {e : ℕ} (h : Mixed.witness d e)
    (p : Weights) (hp : Limited p) (g : ℕ) :
    pending rows t d p g ≤ g * Response.limit e + sum rows t d g := by
  induction g generalizing p with
  | zero =>
    simp only [pending,Response.mean,Response.future,Response.reached,Window.visits,
      Backward.danger,Backward.reach,flag_false not_false,Fintype.expect_const,
      mul_zero,Finset.sum_const_zero,Nat.cast_zero,zero_mul,sum,Finset.sum_range_zero,
      zero_add,le_refl]
  | succ g ih =>
    have he : pending rows t d p (g+1) =
        Response.mean rows (fun a => ∑ y, p a y * Response.charge t d a y g) +
        Response.mean rows (fun a => ∑ y, p a y * Response.bias t d a y g) +
          pending rows t d (shift t d p) g := by
      unfold pending
      rw [←Response.mean_add,←Response.mean_add]
      apply congrArg (Response.mean rows)
      funext a
      simp only [Response.recursion,mul_add,Finset.sum_add_distrib]
      rw [Response.adjoint]
      rfl
    rw [he]
    refine (add_le_add (add_le_add (local_bound rows t d p hp hd h g)
      (reuse_bound rows t d p hp g)) (ih _ (after t d p hp))).trans_eq ?_
    rw [Nat.cast_succ,sum,sum,Finset.sum_range_succ]
    ring

def uniformCount : Weights := fun _ _ => 1/Fintype.card Frame

theorem admissible : Limited uniformCount := by
  constructor
  · intro a y
    unfold uniformCount
    positivity
  · intro a
    simp only [uniformCount,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    rw [←mul_div_assoc,mul_one,div_self (by positivity)]
  intro a y
  exact div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 2786) (by positivity)

theorem uniform_eq (g : ℕ) : Backward.mass μ (Backward.danger t d g) =
    pending rows t d uniformCount g := by
  rw [Backward.from_keys,←Response.average rows (fun z a => Backward.danger t d g a z)]
  apply congrArg (Response.mean rows)
  funext a
  simp only [uniformCount,Response.future,Response.reached,Window.visits]
  rw [Fintype.expect_eq_sum_div_card,←Finset.mul_sum,one_div,div_eq_inv_mul]

theorem danger (hd : 42 ≤ d) {e : ℕ} (h : Mixed.witness d e)
    (g : ℕ) (hg : g ≤ 5516) :
    Backward.mass μ (Backward.danger t d g) ≤ g * Response.limit e + Parity.reserve g := by
  rw [uniform_eq]
  exact (weighted rows t d hd h _ admissible g).trans
    (add_le_add le_rfl (summed rows t d hd g hg))
end Circuit.Countdown
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
