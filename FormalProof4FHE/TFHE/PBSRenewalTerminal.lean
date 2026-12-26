module
public import FormalProof4FHE.TFHE.PBSRenewalChains
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Renewal
open Triple.Dormant Energy
open Merge (Key state)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool)
local notation "μ" => Merge.keys rows
local notation "ν" => inputLaw rows 1

/-- This comparison observes just a single time. The paths need not
satisfy any test, including correctness or absence of returns. -/
def coincide (j : ℕ) :=
  ((μ).prod ((ν).prod ν)).real {w | state t b j w.1 w.2.1 = state t b j w.1 w.2.2}

theorem propagate (k : Key) (x y : Inputs 1) {i j : ℕ} (h : i ≤ j)
    (he : state t b i k x = state t b i k y) : state t b j k x = state t b j k y := by
  induction h with
  | refl => exact he
  | step h ih => exact Merge.stable t b _ k x y ih

theorem monotone : Monotone (coincide rows t b) := by
  intro i j hij
  exact measureReal_mono fun _ h => propagate t b _ _ _ hij h

theorem below (d i j : ℕ) (h : i ≤ j) :
    Merge.energy rows t b d i ≤ Fintype.card Merge.Frame * coincide rows t b j := by
  refine mul_le_mul_of_nonneg_left
    ((measureReal_mono ?_).trans (monotone rows t b h)) (by positivity)
  exact fun _ p => p.2.2

theorem total (d g j : ℕ) (hg : g ≤ j+1) :
    Merge.total rows t b d g ≤
      (g:ℝ)*(Fintype.card Merge.Frame * coincide rows t b j) := by
  have h := Finset.sum_le_sum (s := Finset.range g) (fun i hi =>
    below rows t b d i j (by have := Finset.mem_range.mp hi;omega))
  rwa [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h
end Circuit.Renewal
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
