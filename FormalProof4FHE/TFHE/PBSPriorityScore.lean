module
public import FormalProof4FHE.TFHE.PBSPriorityWeight
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Priority
open Double Triple.Dormant Fiber

/-- Count only stalls with an available shift at the preceding
request. This is a statistic of the requests, in reverse time order. -/
def score (k : ℕ) : List Cipher → ℝ
  | [] => 0
  | x::cs => score k cs + flag (ready cs ∧ stalls k cs x)

def pairs (k : ℕ) (cs : List Cipher) := score k cs * (score k cs - 1)

variable (k : ℕ)
theorem integral_score (cs : List Cipher) : score k cs = 0 ∨ 1 ≤ score k cs := by
  induction cs with
  | nil => exact Or.inl rfl
  | cons x cs ih =>
    rw [score]
    unfold flag
    split
    · right
      rcases ih with h|h <;> linarith
    simpa only [add_zero]

theorem score_nonneg (cs : List Cipher) : 0 ≤ score k cs :=
  (integral_score k cs).elim (fun h => h.ge) (fun h => zero_le_one.trans h)

theorem pairs_nonneg (cs : List Cipher) : 0 ≤ pairs k cs := by
  unfold pairs
  rcases integral_score k cs with h|h
  · simp [h]
  exact mul_nonneg (score_nonneg _ _) (sub_nonneg.mpr h)

theorem next (x : Cipher) (cs : List Cipher) :
    pairs k (x::cs) = pairs k cs + 2 * (score k cs * flag (ready cs ∧ stalls k cs x)) := by
  unfold pairs
  rw [score,flag]
  split <;> ring

theorem grow (x : Cipher) (cs : List Cipher) : height cs ≤ height (x::cs) := by
  rw [progress]
  exact Nat.le_add_right _ _

variable (s : Setup stock) (t : Twiddles) (input : ℕ → Cipher) (w : Sample)
local notation "C" => prior s t input w

theorem missing (os : List Op) (h : Signed.clear t s input w os)
    (hk : height (C os) < k) :
    (os.length:ℝ) ≤ score k (C os) + height (C os) + 1 := by
  induction os with
  | nil =>
    rw [List.length_nil,Nat.cast_zero]
    exact add_nonneg (add_nonneg (score_nonneg _ _) (Nat.cast_nonneg _)) zero_le_one
  | cons o os ih =>
    rw [prior] at hk ⊢
    rw [Signed.clear] at h
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,score,progress]
    have he := lt_of_le_of_lt (grow _ _) hk
    have hi := ih h.2 he
    by_cases hs : (reduce (C os)).stuck (request s t input w os o)
    · rw [ite_eq_left hs,Nat.add_zero]
      by_cases hn : os = []
      · rw [hn,List.length_nil,Nat.cast_zero]
        exact add_le_add_left (add_nonneg (add_nonneg (score_nonneg _ _)
          (flag_nonneg _)) (Nat.cast_nonneg _)) 1
      have hr : ready (C os) := by
        cases os with
        | nil => contradiction
        | cons p ps => exact h.2.1
      rw [flag_true (show ready (C os) ∧ stalls k (C os) (request s t input w os o)
        from ⟨hr,he,hs⟩)]
      linarith
    rw [ite_eq_right hs,Nat.cast_add,Nat.cast_one]
    have hf := flag_nonneg (ready (C os) ∧ stalls k (C os) (request s t input w os o))
    linarith
end Circuit.Priority
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
