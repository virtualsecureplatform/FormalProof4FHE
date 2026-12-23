module
public import FormalProof4FHE.TFHE.PBSPhaseSumNorm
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

variable [Nonempty X] (D : ℕ)
variable (hr : regular sample label e) (he : 0 ≤ e) (hd : fibres v r D)
variable (hl : r ≤ L.count (v ∘ label))

def cost (e : ℝ) (q r D : ℕ) := (e*q)^r * D

include hr he hd hl in
theorem smooth (h : ∀ s, (∑ a, F s a ^ 2) ≤ K) (s : S) :
    (walk sample state L F s z)^2 ≤ cost e (Fintype.card S) r D * K := by
  have hc : control v (0+r) F (D*K) := by
    rw [zero_add]
    exact fun p a => (lift v r a D hd (F p)).trans
      (mul_le_mul_of_nonneg_left (h p) (by positivity))
  have hu := interval sample state label L F v 0 hr he r hl hc s z
  rwa [start,←mul_assoc] at hu

def finish (target : A) (_ : S) (a : A) := flag (a = target)

def weight (s : S) (z u : A) := walk sample state L (finish u) s z

omit [Fintype A] [Fintype S] [Nonempty X] in
theorem nonnegative (s : S) (u : A) : 0 ≤ weight sample state L s z u := by
  induction L generalizing s z with
  | nil => exact flag_nonneg _
  | cons a L ih => exact Finset.expect_nonneg fun _ _ => ih _ _
end Circuit.PhaseSum
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
