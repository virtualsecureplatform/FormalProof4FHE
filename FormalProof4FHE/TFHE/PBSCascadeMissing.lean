module
public import FormalProof4FHE.TFHE.PBSCascadeRoute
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

variable (w : Sample)

theorem missing (ha : 1 ≤ a) (os : List Op) (h : Signed.clear t s input w os)
    (hk : height (prior s t input w os) ≤ k) :
    (os.length:ℝ) ≤ count a k (prior s t input w os) + height (prior s t input w os) + a := by
  induction os with
  | nil =>
    rw [List.length_nil,Nat.cast_zero]
    exact add_nonneg (add_nonneg (count_nn _ _ _)
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  | cons o os ih =>
    by_cases hs : os.length < a
    · exact (Nat.cast_le.mpr (show (o::os).length ≤ a from hs)).trans
        (le_add_of_nonneg_left (add_nonneg (count_nn _ _ _) (Nat.cast_nonneg _)))
    rw [prior] at hk ⊢
    rw [Signed.clear] at h
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,count,progress]
    have he := (Priority.grow _ _).trans hk
    have hi := ih h.2 he
    by_cases hu : (Priority.reduce (prior s t input w os)).stuck (request s t input w os o)
    · rw [ite_eq_left hu,Nat.add_zero]
      have hr : Priority.ready (prior s t input w os) := by
        cases os with
        | nil => simp at hs;omega
        | cons p ps => exact h.2.1
      have hx : a ≤ (prior s t input w os).length := by rw [prior_length];omega
      rw [flag_true (show a ≤ (prior s t input w os).length ∧
        Priority.ready (prior s t input w os) ∧
        stall k (prior s t input w os) (request s t input w os o) from ⟨hx,hr,he,hu⟩)]
      linarith
    rw [ite_eq_right hu,Nat.cast_add,Nat.cast_one]
    have hf := flag_nonneg (a ≤ (prior s t input w os).length ∧
      Priority.ready (prior s t input w os) ∧
      stall k (prior s t input w os) (request s t input w os o))
    linarith

def low (os : List Op) (w : Sample) :=
  Signed.clear t s input w os ∧ height (prior s t input w os) ≤ k

theorem detects (ha : 1 ≤ a) (os : List Op) (hm : k+a+2 ≤ os.length) :
    flag (low k s t input os w) * ((os.length-k-a:ℕ) * ((os.length-k-a:ℕ)-1:ℝ)) ≤
      doubleCount a k (prior s t input w os) := by
  by_cases h : low k s t input os w
  · rw [flag_true h,one_mul]
    have hu := missing a k s t input w ha os h.1 h.2
    have hj : (height (prior s t input w os) : ℝ) ≤ k := Nat.cast_le.mpr h.2
    have hf : ((os.length-k-a:ℕ):ℝ) ≤ count a k (prior s t input w os) := by
      rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
      linarith
    have hp : (1:ℝ) ≤ (os.length-k-a:ℕ) := by exact_mod_cast (show 1 ≤ os.length-k-a by omega)
    exact mul_le_mul hf (sub_le_sub hf le_rfl) (sub_nonneg.mpr hp) (count_nn _ _ _)
  rw [flag_false h,zero_mul]
  exact double_nn _ _ _
end Circuit.Cascade
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
