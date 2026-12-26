module
public import FormalProof4FHE.TFHE.PBSOverflowSquare
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Overflow
open Triple.Dormant
open Merge (Frame Key state)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool)
local notation "μ" => Merge.keys rows
local notation "ν" => inputLaw rows 1

/-- Only one observation time, no conditions on the earlier gates. -/
def value (j : ℕ) (a : ℝ) :=
  loss μ ν (fun _ _ => True) (state t b j) a

theorem future (k : Key) (x : Inputs 1) (i j : ℕ) (h : i ≤ j) :
    (Merge.advanceState t k)^[j-i] (state t b i k x) = state t b j k x := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  clear h
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [Function.iterate_succ_apply',ih,Nat.add_succ,Merge.transition]

theorem monotone {a : ℝ} (ha : 0 ≤ a) : Monotone (fun j => value rows t b j a) := by
  intro i j h
  have he : (fun k => (Merge.advanceState t k)^[j-i] ∘ state t b i k) = state t b j := by
    funext k x
    exact future t b k x i j h
  exact (push μ ν (fun _ _ => True) (state t b i)
    (fun k => (Merge.advanceState t k)^[j-i]) ha).trans_eq (by rw [he];rfl)

theorem previous_test {a : ℝ} (ha : 0 < a) (j : ℕ) :
    value rows t b j a ≤ (Fintype.card Frame * Renewal.coincide rows t b j) / (4*a) := by
  refine (square μ ν (fun _ _ => True) (state t b j) ha).trans_eq ?_
  simp only [Merge.moment,Merge.together,true_and,Renewal.coincide]

theorem second {a : ℝ} (ha : 0 < a) :
    value rows t b 1 a ≤ 8357 / (4*a) :=
  (square μ ν (fun _ _ => True) (state t b 1) ha).trans
    (div_le_div_of_nonneg_right (Edge.mass rows t b _) (by positivity))
end Circuit.Overflow
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
