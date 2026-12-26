module
public import FormalProof4FHE.TFHE.PBSPhaseSumMove
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.PhaseSum
open Double Triple.Dormant
open scoped Classical
variable {X S Y B A : Type} [Fintype X] [Fintype S] [Fintype B] [Fintype A] [AddCommGroup A]

variable (sample : S → X → Y) (state : Y → S) (label : Y → B)
variable (w : Y → A) (L : List (Y → A)) (F : S → A → ℝ)
variable (v : B → A) (r : ℕ) (z : A)

variable {K e : ℝ}

omit [Fintype A] in
theorem interval [Nonempty X] (hr : regular sample label e) (he : 0 ≤ e) (m : ℕ)
    (hl : m ≤ L.count (v ∘ label)) (hc : control v (r+m) F K) :
    control v r (walk sample state L F) ((e * Fintype.card S)^m * K) := by
  induction L generalizing r m with
  | nil =>
    simp only [List.count_nil,Nat.le_zero] at hl
    subst m
    simpa [walk] using hc
  | cons a L ih =>
    rw [walk]
    by_cases h : m ≤ L.count (v ∘ label)
    · exact skip _ _ _ _ _ _ (ih _ _ h hc)
    rw [List.count_cons] at hl
    split at hl
    · rename_i hh
      obtain rfl : a = v ∘ label := beq_iff_eq.mp hh
      cases m with
      | zero => omega
      | succ m =>
        rw [show r+(m+1) = r+1+m by omega] at hc
        rw [pow_succ',mul_assoc]
        exact collect sample state label _ v r hr he (ih (r+1) m (by omega) hc)
    omega
end Circuit.PhaseSum
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
