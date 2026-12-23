module
public import FormalProof4FHE.TFHE.PBSPinnedFirst
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Pinned
open Triple.Dormant Nibble
open Hybrid (Registers)
variable (t : Twiddles) (d : ℕ)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
variable (os : List Op) (o : Op)
variable {ι : Type} (P : ι → ℕ)
open scoped Classical

/-- The indices can be chosen after observing the actual prefix.
The extra value at the end allows unused slots, including at gate one. -/
abbrev Choices (l m : ℕ) := Fin m → Fin (l+1)

def within (m : ℕ) (b : Book) :=
  ∃ p : Choices os.length m, passes os o (fun i => (p i).val) b

def expense (l m : ℕ) : ℝ := (2048 * ((l:ℝ)+1))^m

theorem expense_ge (l m : ℕ) : 1 ≤ expense l m := by
  refine one_le_pow₀ ?_
  have : 0 ≤ (l:ℝ) := by positivity
  linarith

theorem expense_le {l L : ℕ} (hl : l < L) (m : ℕ) :
    expense l m ≤ (2048 * (L:ℝ))^m := by
  refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ (by norm_num)) _
  exact_mod_cast hl

theorem adaptive (m : ℕ) (x : Hybrid.Base n) (hd : 42 ≤ d) :
    (𝔼 V, flag (first t d bits os o x V ∧ within os o m (actual t bits os x V))) ≤
      expense os.length m * target t d bits os o x := by
  let g (p : Choices os.length m) V :=
    first t d bits os o x V ∧ passes os o (fun i => (p i).val) (actual t bits os x V)
  have he (V) : flag (first t d bits os o x V ∧ within os o m (actual t bits os x V)) ≤
      ∑ p, flag (g p V) := by
    refine le_trans ?_ (Double.union_flags fun p => g p V)
    apply monoFlag
    rintro ⟨h,p,hp⟩
    exact ⟨p,h,hp⟩
  refine le_trans (Finset.expect_le_expect fun V _ => he V) ?_
  rw [Finset.expect_sum_comm]
  refine le_trans (Finset.sum_le_sum fun p _ =>
    first_cost t d bits os o (fun i => (p i).val) x hd) ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  simp only [Choices,cost,expense,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_add,
    Nat.cast_one,mul_pow]
  exact le_of_eq (by ring)
end Circuit.Pinned
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
