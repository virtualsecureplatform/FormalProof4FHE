module
public import FormalProof4FHE.TFHE.PBSCascadeMissing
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

/-- The number of successful pivots before request m+1 cannot
exceed m. Use the smaller cover for these early requests. -/
def fee (m : ℕ) (o : Op) := Priority.rate s t r (Priority.reuse o) (width (min k m)) R

def spent : List Op → ℝ
  | [] => 0
  | o::os => spent os + fee k s t r R os.length o

theorem fee_nn (m : ℕ) (o : Op) : 0 ≤ fee k s t r R m o := Real.sqrt_nonneg _

theorem spent_nn (os : List Op) : 0 ≤ spent k s t r R os := by
  induction os with
  | nil => exact le_rfl
  | cons o os ih => exact add_nonneg ih (fee_nn _ _ _ _ _ _ _)

def recorded (os : List Op) (o : Op) (W : SwitchMasks) :=
  a ≤ ((C) W os).length ∧ Priority.ready ((C) W os) ∧
  stall k ((C) W os) (request s t input (R,W,r) os o)

theorem bound (os : List Op) (o : Op) (hl : os.length < a ∨ readsLast o)
    (f : List Cipher → ℝ) (hf : ∀ cs, 0 ≤ f cs) :
    (𝔼 W, f ((C) W os) * flag (recorded a k s t input r R os o W)) ≤
      (𝔼 W, f ((C) W os)) * fee k s t r R os.length o := by
  cases os with
  | nil =>
    have he (W : SwitchMasks) : ¬recorded a k s t input r R [] o W := fun h => h.2.1
    simp only [flag_false (he _),mul_zero,Fintype.expect_const]
    exact mul_nonneg (Finset.expect_nonneg fun _ _ => hf _) (fee_nn _ _ _ _ _ _ _)
  | cons p os =>
    rcases hl with h|h
    · have he (W : SwitchMasks) : ¬recorded a k s t input r R (p::os) o W := by
        intro hh
        have hx := hh.1
        rw [prior_length] at hx
        omega
      simp only [flag_false (he _),mul_zero,Fintype.expect_const]
      exact mul_nonneg (Finset.expect_nonneg fun _ _ => hf _) (fee_nn _ _ _ _ _ _ _)
    refine le_trans ?_ (Priority.weighted s t input os p o r R (menu_bound (min k (p::os).length))
      h (width_pos _) f hf)
    refine Finset.expect_le_expect fun W _ => mul_le_mul_of_nonneg_left (monoFlag ?_) (hf _)
    intro he
    refine ⟨he.2.1,le_min he.2.2.1 ?_,he.2.2.2⟩
    have hv (cs) : height cs ≤ cs.length := by
      rw [← (Priority.valid cs).2.1]
      exact Nat.le_add_right _ _
    exact (hv _).trans_eq (prior_length _ _ _ _ _)

theorem change_pair (os : List Op) (o : Op) (W : SwitchMasks) :
    doubleCount a k ((C) W (o::os)) = doubleCount a k ((C) W os) +
      2 * (count a k ((C) W os) * flag (recorded a k s t input r R os o W)) := by
  unfold doubleCount recorded
  simp only [prior,count,flag]
  split <;> ring
end Circuit.Cascade
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
