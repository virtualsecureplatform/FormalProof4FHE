module
public import FormalProof4FHE.TFHE.PBSParityTwoSides
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Parity
open Triple.Dormant Double Fiber
open Hybrid (Registers Bits)
variable (t : Twiddles) (d : ℕ) {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
variable (os : List Op) (o : Op) (tail : List Op)

/-- Upper bound on the total change induced by the last m
corrections, even after an arbitrary comparison prefix. -/
def reserve (m : ℕ) := 181/28 * charge m

theorem reserve_step {m : ℕ} (hm : m+1 ≤ 5516) :
    charge m + reserve m = reserve (m+1) := by
  have he : Folded.price m = Folded.price (m+1) * (181/209) := by
    rw [Folded.price,Folded.price,show 5516-m = 5516-(m+1)+1 by omega,
      pow_succ (181/209:ℝ),mul_assoc]
  unfold reserve charge
  rw [he]
  ring

theorem reversal (ps : List Op) : Fiber.linked (ps.reverse ++ [o]) →
    Fiber.linked ps.reverse := by
  suffices ∀ xs, Fiber.linked (xs ++ [o]) → Fiber.linked xs from this _
  intro xs
  induction xs with
  | nil => exact fun _ => trivial
  | cons x xs ih =>
    rw [List.cons_append,Fiber.linked,Fiber.linked]
    rintro ⟨hl,hh⟩
    exact ⟨Or.inr (hl.resolve_left (by simp)),ih hh⟩

theorem segment (bs : List Op) (h : Fiber.linked bs.reverse) (hn : bs.length ≤ 5516) :
    |Hybrid.accumulate (Hybrid.response t d bits rows) bs os| ≤ reserve bs.length := by
  induction bs generalizing os with
  | nil =>
    rw [Hybrid.accumulate,abs_zero]
    exact mul_nonneg (by norm_num) (charge_nonneg _)
  | cons a bs ih =>
    rw [List.reverse_cons] at h
    rw [List.length_cons] at hn ⊢
    have he := control t d bits rows os a bs.reverse h (by rw [List.length_reverse]; omega)
    rw [List.length_reverse] at he
    rw [Hybrid.accumulate]
    exact (abs_add_le _ _).trans ((add_le_add he
      (ih (a::os) (reversal a bs h) (by omega))).trans_eq (reserve_step hn))
end Circuit.Parity
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
