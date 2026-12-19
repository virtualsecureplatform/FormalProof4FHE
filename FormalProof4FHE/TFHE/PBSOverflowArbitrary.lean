module
public import FormalProof4FHE.TFHE.PBSOverflowStable
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Overflow
open Triple.Dormant
set_option exponentiation.threshold 1024
open Merge (Frame Key state)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool)
local notation "μ" => Merge.keys rows
local notation "ν" => inputLaw rows 1

theorem saturated {a : ℝ} (ha : 0 ≤ a) (i : ℕ) :
    value rows t b i a ≤ value rows t b last a :=
  upper rows t b last le_rfl ha i

/-- This is a local joint event, even at indices beyond the useful
range of the union bound for a whole circuit. -/
def localMiss (d i : ℕ) (w : Key × Inputs 1) :=
  Merge.good t b 42 w.1 w.2 i ∧ ¬Merge.good t b d w.1 w.2 (i+1)

theorem single_index {d e c : ℕ} (h : Mixed.witness d e) (he : e = c + 41)
    (i : ℕ) (hv : value rows t b i (2^c) ≤ 1/2^42) :
    ((μ).prod ν).real (Set.ofPred (localMiss t b d i)) ≤ 1/2^40 := by
  refine (single rows t b h i i le_rfl (by positivity : (0:ℝ) ≤ 2^c)).trans ?_
  refine (add_le_add le_rfl (add_le_add le_rfl hv)).trans ?_
  have hh : (2:ℝ)^c * (1/2^e) = 1/2^41 := by
    rw [he,pow_add]
    field_simp
  rw [hh]
  norm_num

theorem any_index {d e c : ℕ} (h : Mixed.witness d e) (he : e = c + 41)
    (hv : value rows t b last (2^c) ≤ 1/2^42) (i : ℕ) :
    ((μ).prod ν).real (Set.ofPred (localMiss t b d i)) ≤ 1/2^40 :=
  single_index rows t b h he i ((saturated rows t b (by positivity) i).trans hv)

theorem local42 (hv : value rows t b last (2^156) ≤ 1/2^42) (i : ℕ) :
    ((μ).prod ν).real (Set.ofPred (localMiss t b 42 i)) ≤ 1/2^40 :=
  any_index rows t b Mixed.at42 rfl hv i

theorem local48 (hv : value rows t b last (2^102) ≤ 1/2^42) (i : ℕ) :
    ((μ).prod ν).real (Set.ofPred (localMiss t b 48 i)) ≤ 1/2^40 :=
  any_index rows t b Mixed.at48 rfl hv i
end Circuit.Overflow
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
