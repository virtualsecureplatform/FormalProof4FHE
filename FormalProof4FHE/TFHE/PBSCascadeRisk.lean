module
public import FormalProof4FHE.TFHE.PBSCascadeLocal
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Cascade
open Double Triple.Dormant Fiber Priority
variable (a k : ℕ) (s : Setup stock) (t : Twiddles) (input : ℕ → Cipher) (r : RowWords)
    (R : RingTape)
local notation "C" => fun W => prior s t input (R,W,r)

variable (os : List Op) (p o : Op)
local notation "N" => (p::os)
local notation "M" => (os.length+1)
local notation "Wgt" => factor k s t input N
local notation "T" => Priority.rate s t r (Priority.reuse o) (spanSize k M)
open Signed (mobile nudge shiftPerm)

variable {l : ℕ} (v : ℚ)

def reserve (k : ℕ) (v : ℚ) := v * expense (Bundle.price k)
def multiplier (k : ℕ) (v : ℚ) := Real.sqrt (3 * reserve k v)
def cost (k : ℕ) (v : ℚ) (m : ℕ) := multiplier k v * Priority.toll k m

theorem reserve_nn (hv : 0 ≤ v) : 0 ≤ reserve k v :=
  mul_nonneg (Rat.cast_nonneg.mpr hv) (expense_nonneg (Bundle.price_pos _).le)

theorem cost_nn (m : ℕ) : 0 ≤ cost k v m :=
  mul_nonneg (Real.sqrt_nonneg _) (Priority.toll_nonneg _ _)

theorem applied (hc : admissible a l v) (hk : k ≤ 2662)
    (hm : l ≤ M) (hl : route a N) (h : readsLast o) :
    (𝔼 R, 𝔼 W, flag (stops k s t input N o (R,W,r))) ≤ cost k v M := by
  have hb : (𝔼 R, (𝔼 W, Real.sqrt (Wgt (R,W,r)))^2) ≤ 3*reserve k v := by
    have hg := average a k s t input r hc N hm hl hk
    rw [reserve,←mul_assoc]
    refine le_trans ?_ hg
    refine Finset.expect_le_expect fun R _ => le_trans (Smooth.square _) ?_
    simp only [Real.sq_sqrt (factor_nn _ _ _ _ _ _)]
    exact le_rfl
  refine (Finset.expect_le_expect (fun R _ => outer k s t input r R os p o hk h)).trans ?_
  apply le_of_sq_le_sq _ (cost_nn _ _ _)
  obtain ⟨_,_,hv,_⟩ := of_decide_eq_true hc
  have hn := mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (reserve_nn k v (zero_le_one.trans hv))
  rw [cost,mul_pow,Priority.toll_sq,multiplier,Real.sq_sqrt hn]
  exact (Smooth.cauchy _ _).trans (mul_le_mul hb (Priority.mean_rate _ _ _ _
    (by unfold spanSize;positivity)) (Finset.expect_nonneg fun _ _ => sq_nonneg _) hn)
end Circuit.Cascade
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
