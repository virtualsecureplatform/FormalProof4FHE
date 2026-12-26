module
public import FormalProof4FHE.TFHE.PBSSieveRemain
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Sieve
open Double Triple.Dormant
variable {n : ℕ} (bits : Fin (n+1) → Bool) (t : Twiddles) (d : ℕ)
variable (rows : RowLaws stock) (os : List Op) (o : Op)
variable {p q r : ℕ}
local notation "P" => stockLaw rows (n+1)
local notation "F" => fun l => Measure.real P (Set.ofPred (Tilt.failure bits t d l))
local notation "D" => Cone.distinct n os
local notation "U" => fun l => (List.length l:ℝ) * (1/2^40)

variable (z : Price)

theorem add_cost {f h l u w m a b : ℝ}
    (hh : f + m*(a-b) ≤ l*a + u) (hf : h ≤ f + b + w) :
    h + (m+1)*(a-b) ≤ (l+1)*a + (u+w) := by
  linarith only [hh,hf]

theorem skip_cost {f h l u m a b : ℝ}
    (hh : f + m*(a-b) ≤ l*a + u) (hf : h ≤ f + a) :
    h + m*(a-b) ≤ (l+1)*a + u := by
  linarith only [hh,hf]

/-- Restart from a fully certified prefix, pay the structural price where
possible, and retain only the remaining single-gate contributions. -/
theorem ledger (H : Hybrid.Budget d p q) (hp : 50 ≤ p) (hu : d ≤ 69)
    {c : ℝ} (hz : ∀ l a, openGate n (a::l) →
      (F) (a::l) ≤ (F) l + c + z l a) :
    (F) os + number n os * (1/2^40 - c) ≤ os.length * (1/2^40) + outstanding z n os := by
  induction os with
  | nil =>
    simp only [Rooted.base bits t d rows,number,Nat.cast_zero,zero_mul,add_zero,List.length_nil,
      outstanding,le_refl]
  | cons o os ih =>
    rw [outstanding,number]
    split
    next hc =>
      rw [Nat.cast_zero,zero_mul,add_zero,add_zero]
      exact reset bits t d rows _ H.low hu hc
    next hc =>
      rw [List.length_cons,Nat.cast_succ]
      split
      next hk => exact skip_cost ih (Frontier.step50 bits t d rows os o H hp hk)
      next hk =>
        rw [Nat.cast_succ]
        exact add_cost ih (hz os o ⟨hc,hk⟩)

theorem lower (h : ∀ l a, (F) l + z l a ≤ (F) (a::l)) (hz : ∀ l a, 0 ≤ z l a) :
    outstanding z n os ≤ (F) os := by
  induction os with
  | nil => rw [outstanding]; exact measureReal_nonneg
  | cons o os ih =>
    rw [outstanding]
    split
    · exact measureReal_nonneg
    split
    · exact (le_add_of_le_of_nonneg ih (hz _ _)).trans (h _ _)
    exact (add_le_add ih le_rfl).trans (h _ _)
end Circuit.Sieve
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
