module
public import FormalProof4FHE.TFHE.PBSTiltWalk
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Tilt
open Triple.Dormant Energy

def drift {n : ℕ} (v : Fin n → Bool) : ℝ := (∑ i, (selector (v i)).natAbs : ℕ) - (n:ℝ)/2

theorem drift_cons {n : ℕ} (b : Bool) (v : Fin n → Bool) :
    drift (Fin.cons b v : Fin (n+1) → Bool) =
      ((selector b).natAbs:ℝ) - 1/2 + drift v := by
  simp only [drift,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,Nat.cast_add,Nat.cast_one]
  ring

theorem split_bit (n : ℕ) (F : ℝ → ℝ) :
    (𝔼 v : Fin (n+1) → Bool, F (drift v)) =
      ((𝔼 v : Fin n → Bool, F (1/2 + drift v)) +
        (𝔼 v : Fin n → Bool, F (-1/2 + drift v)))/2 := by
  let e := Fin.consEquiv (fun _ : Fin (n+1) => Bool)
  have he := Fintype.expect_equiv e (fun v => F (drift (e v))) (fun v => F (drift v))
    (fun _ => rfl)
  rw [← he,← Finset.univ_product_univ,Finset.expect_product,
    Fintype.expect_eq_sum_div_card,Fintype.sum_bool,Fintype.card_bool]
  have hc (b : Bool) (v : Fin n → Bool) : drift (e (b,v)) =
      ((selector b).natAbs:ℝ) - 1/2 + drift v := drift_cons b v
  norm_num [hc,selector]

/-- Log moment for a quadratic of the exact centered binary weight.
The induction applies to the actual primitive bit draws. -/
theorem binary (a : ℝ) (ha : 0 ≤ a) (n : ℕ) (hd : (n:ℝ)*a < 2) (x : ℝ) :
    (𝔼 v : Fin n → Bool, Real.exp (a*(x+drift v)^2)) ≤ Real.exp (cap a n x) := by
  induction n generalizing x with
  | zero => simp [drift,cap,scale]
  | succ n ih =>
    rw [Nat.cast_succ] at hd
    have hl : (n:ℝ)*a < 2 := by linarith
    rw [split_bit n (fun t => Real.exp (a*(x+t)^2))]
    refine le_trans ?_ (walk_step a n ha hd x)
    simp only [← add_assoc,neg_div,← sub_eq_add_neg]
    exact div_le_div_of_nonneg_right (add_le_add (ih hl _) (ih hl _)) (by norm_num)

end Tilt
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
