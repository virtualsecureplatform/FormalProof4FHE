module
public import FormalProof4FHE.TFHE.PBSClippedArm
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Clipped
open Triple.Dormant
open Merge (Key Frame state intended)
variable (rows : RowLaws stock) (t : Twiddles) (b c : Fin 1 → Bool) (m n : ℕ) (d : ℕ)
local notation "μ" => Merge.keys rows
local notation "ν" => inputLaw rows 1
local notation "λ₀" => Measure.prod μ (Measure.prod ν ν)

def issue (w : Edge.Runs) :=
  let z := state t b m w.1 w.2.1
  let u := state t c n w.1 w.2.2
  early t b m d w.1 z ∨ early t c n d w.1 u ∨
    Paired.reject t (intended b m) (intended c n) d (z,u) w.1

theorem bound {e : ℕ} {a v : ℝ} (h : Mixed.witness d e) (ha : 0 ≤ a) (hv : 0 ≤ v) :
    (λ₀).real (Set.ofPred (issue t b c m n d)) ≤
      Overflow.value rows t b m a + Overflow.value rows t c n v +
        (a*m + v*n + a*v) * (1/2^e) := by
  refine (integrated μ ν ν (state t b m) (state t c n) ha hv
    (early t b m d) (early t c n d)
    (fun k p => Paired.reject t (intended b m) (intended c n) d p k)).trans ?_
  refine add_le_add le_rfl ?_
  exact (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (charged rows t b m d h) ha)
    (mul_le_mul_of_nonneg_left (charged rows t c n d h) hv))
    (mul_le_mul_of_nonneg_left (Mixed.pair_bound rows t _ _ h) (mul_nonneg ha hv))).trans_eq (by ring)
end Circuit.Clipped
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
