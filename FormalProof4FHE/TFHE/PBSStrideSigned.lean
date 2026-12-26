module
public import FormalProof4FHE.TFHE.PBSStrideMove
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Stride
open Triple.Dormant
private theorem next_exp {x : ℝ} (h : |x| ≤ 1/2) :
    Real.exp x ≤ 1 + x + x^2/2 + x^3/6 + x^4/18 := by
  have ht := (abs_le.mp (Real.exp_bound (h.trans (by norm_num))
    (show (0:ℕ) < 4 by decide))).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at ht
  rw [show |x|^4 = x^4 by exact Even.pow_abs (by decide : Even 4) x] at ht
  linarith [sq_nonneg (x^2)]


def digit4 (h : Fin 32) (j : Fin 8) := h + 4 * (j.val : Fin 32)

private theorem major_le (b : Bool) (k : Fin 32) :
    (∑ j, Wide.major b (digit4 k j)) ≤ 167429120 := by
  rw [← List.sum_ofFn]
  fin_cases k <;> cases b <;> decide +kernel

theorem field_mgf (b : Bool) (k : Fin 32) :
    (𝔼 j, Real.exp (cost b (digit4 k j))) ≤ Real.exp (104/1000) := by
  have hm (j : Fin 32) : Real.exp (cost b j) ≤ (Wide.major b j:ℝ)/18874368 := by
    have h : |z b j| ≤ 16 := by
      unfold z
      split <;> norm_num [roundingError, halfStep, abs_le] <;> omega
    have hr : |(z b j:ℝ)| ≤ 16 := by exact_mod_cast h
    refine (next_exp (x := cost b j) (by rw [cost,abs_div]; norm_num; linarith)).trans ?_
    unfold cost Wide.major
    push_cast
    exact le_of_eq (by ring)
  have hr : ((∑ j, Wide.major b (digit4 k j) : ℤ):ℝ) ≤ 167429120 := by
    exact_mod_cast major_le b k
  refine (Finset.expect_le_expect (fun j _ => hm (digit4 k j))).trans ?_
  rw [Fintype.expect_eq_sum_div_card, ← Finset.sum_div, ← Int.cast_sum, Fintype.card_fin]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 104/1000 by norm_num) 3)
  norm_num [Finset.sum_range_succ,Nat.factorial]
  push_cast at hr
  linarith

abbrev Steps := RoundIdx → Fin 8
def vector (y : Steps) : Vector := fun i => ((y i).val:Z)
def low (v : Vector) (y : Steps) := fun i => digit4 (fields v i) (y i)

theorem field_add (v : Vector) (y : Steps) :
    fields (v + fun i => 4 * vector y i) = low v y := by
  funext i
  apply Fin.ext
  simp only [low,fields,digit4,vector,Pi.add_apply,Fin.val_add,Fin.val_mul,
    Fin.val_natCast,show (4:Z).val = 4 from rfl,show (4:Fin 32).val = 4 from rfl]
  have h := (y i).isLt
  omega

theorem side (key : RoundIdx → Bool) (v : Vector) :
    (𝔼 y, flag (195/2 ≤ signedSum key (low v y))) ≤ 1/2^46 := by
  refine exp_tail (fun y => signedSum key (low v y)) (b := 195/2)
    (exp_product (fun i j => cost (key i) (digit4 (fields v i) j))
      (fun i => field_mgf _ _)) (fun _ h => h) ?_
  rw [Fintype.card_fin,show stock.n = 630 by rfl]
  push_cast
  linarith [Real.log_two_lt_d9]

theorem signed_mean (key : RoundIdx → Bool) (v : Vector) :
    (𝔼 y, flag (¬ |signedSum key (low v y)| < 195/2)) ≤ 1/2^45 := by
  have hb := add_le_add (side key v) (side (fun i => !(key i)) v)
  rw [← Finset.expect_add_distrib] at hb
  refine le_trans ?_ (hb.trans (by norm_num))
  apply Finset.expect_le_expect
  intro y _
  have hn : signedSum (fun i => !(key i)) (low v y) = -signedSum key (low v y) := by
    rw [signedSum,signedSum,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases key i <;> simp [cost,z] <;> ring
  rw [hn]
  exact flag_union (by rw [not_lt,abs_eq_max_neg,le_max_iff]; exact id)

end Stride
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
