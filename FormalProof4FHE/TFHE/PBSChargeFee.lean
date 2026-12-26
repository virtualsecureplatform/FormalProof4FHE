module
public import FormalProof4FHE.TFHE.PBSChargeReads
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Charge
open Double Triple.Dormant Coupled
/-- A local contribution per first failure, after accounting separately
for the actual failure of the mask comparison on the prefix. -/
structure Fee (d : ℕ) (c : ℝ) : Prop where
  low : 42 ≤ d
  nonneg : 0 ≤ c
  last : ∀ {n : ℕ} (bits : Fin (n+1) → Bool) (t : Twiddles)
      (rows : RowLaws stock) (os : List Op) (o : Op) {x : ℝ},
    (stockLaw rows (n+1)).real (Set.ofPred (Fiber.broke bits t (o::os))) ≤ x →
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d (o::os))) ≤
      (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) + c + x

variable {d : ℕ}

theorem hybrid {p q : ℕ} (H : Hybrid.Budget d p q) : Fee d (1/2^p) :=
  ⟨H.low,by positivity,fun bits t rows os o => Rooted.last bits t _ rows os o H⟩

def rate (Q : Margin.Quote d) : ℚ := 1/2^79 + (1/2^896 + (1/2^630 + Margin.usage Q))

theorem nonnegative (Q : Margin.Quote d) : 0 ≤ rate Q :=
  add_nonneg (by positivity) (add_nonneg (by positivity) (add_nonneg (by positivity)
    (Margin.usage_nonneg Q)))

set_option exponentiation.threshold 1024 in
theorem quote (Q : Margin.Quote d) (hd : 55 ≤ d) : Fee d (rate Q) := by
  refine ⟨by omega,Rat.cast_nonneg.mpr (nonnegative Q),?_⟩
  intro n bits t rows os o x hx
  obtain ⟨L⟩ := Q.certified
  have hh := (measureReal_mono (s₁ := Set.ofPred (Signed.interrupted bits t (o::os)))
    (s₂ := Set.ofPred (Fiber.broke bits t (o::os)))
    fun v h hi => h (Mirror.shifts t _ _ _ _ hi)).trans hx
  have hf := Margin.via_shift L bits rows t os o hh
  refine (measureReal_mono (fun v => localize bits t os o hd v)).trans
    ((measureReal_union_le _ _).trans ((add_le_add (le_refl ((stockLaw rows (n+1)).real
        (Set.ofPred (Tilt.failure bits t d os)))) ((measureReal_union_le _ _).trans
      (add_le_add ((measureReal_union_le _ _).trans
        (add_le_add (Radius.read_bound rows os o.1) (Radius.read_bound rows os o.2))) hf))).trans_eq ?_))
  rw [rate,Margin.usage]
  push_cast
  ring
end Circuit.Charge
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
