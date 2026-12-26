module
public import FormalProof4FHE.TFHE.PBSAngleCountRecurrence
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.AngleCount
open Triple.Dormant Double Fiber
set_option exponentiation.threshold 18000
variable (s : Setup stock) (t : Twiddles) (r : RowWords)
    (i : Fin 2048) (q : Trial) (R : RingTape) (k : RoundIdx) (u : Vector)
local notation "p" => (fun v => refTrial s t r v i)
local notation "P" => (p u)

variable {A : Poly → Prop} {c : ℝ} (ha : Test A c) (hc : ∀ v, Common (refTrial s t r v i) q)

/-- Sum the geometric series while retaining the initial overlap. -/
theorem geometric {a : ℕ → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (hr : ∀ l : RoundIdx, a (l.val+1) ≤ x + a l.val / 2048)
    (n : ℕ) (hn : n ≤ stock.n) :
    a n ≤ a 0 / 2048^n + 2048/2047*x := by
  induction n with
  | zero =>
    rw [pow_zero,div_one]
    exact le_add_of_nonneg_right (by positivity)
  | succ n ih =>
    refine (hr ⟨n,hn⟩).trans ((add_le_add le_rfl
      (div_le_div_of_nonneg_right (ih (by omega)) (by norm_num))).trans_eq ?_)
    rw [pow_succ,← div_div]
    ring

theorem unit (A : Poly → Prop) (n : ℕ) :
    hits s t r i q A n ≤ 1 := by
  refine Finset.expect_le Finset.univ_nonempty fun _ _ =>
    Finset.expect_le Finset.univ_nonempty fun _ _ => ?_
  unfold flag
  split <;> norm_num

def cost (c : ℝ) := 1/2^6930 + 2048/2047*(c + 1/2^8169)

include ha hc
theorem final :
    hits s t r i q A stock.n ≤ cost c := by
  have h := geometric (a := hits s t r i q A) (add_nonneg ha.nonneg (by positivity))
    (fun l => recur s t r i q l ha hc) _ le_rfl
  unfold cost
  refine h.trans (add_le_add ?_ le_rfl)
  have he : (2048:ℝ)^stock.n = 2^6930 := by
    rw [show (2048:ℝ) = 2^11 by norm_num,← pow_mul]
    rfl
  rw [he]
  exact div_le_div_of_nonneg_right (unit s t r i q A _) (by positivity)

end Circuit.AngleCount
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
