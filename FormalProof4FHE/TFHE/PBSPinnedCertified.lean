module
public import FormalProof4FHE.TFHE.PBSPinnedStock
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
variable (p q r : ℕ)
local notation "law" => stockLaw rows (n+1)
local notation "J" => fun l => Measure.real law (Set.ofPred (Tilt.failure bits t d l))

theorem close (A : Test) (h : os.length ≤ 2^40 → interval t d bits rows os r A)
    (hr : remainder t d bits rows os A ≤ os.length * (1/2^40 - 1/2^r)) :
    (J) os ≤ os.length * (1/2^40) := by
  by_cases hg : 2^40 ≤ os.length
  · refine (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans ?_
    rw [probReal_univ,←mul_div_assoc,mul_one,le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast hg
  exact enough t d bits rows os r (h (le_of_not_ge hg)) hr

theorem certify42 (hr : remainder t 42 bits rows os (dynamic 2) ≤
    os.length * (1/2^40 - 1/2^88)) :
    (law).real (Set.ofPred (Tilt.failure bits t 42 os)) ≤ os.length * (1/2^40) :=
  close t 42 bits rows os 88 _ (cells2_at42 t bits rows os) hr

theorem certify44 (hr : remainder t 44 bits rows os (dynamic 2) ≤
    os.length * (1/2^40 - 1/2^82)) :
    (law).real (Set.ofPred (Tilt.failure bits t 44 os)) ≤ os.length * (1/2^40) :=
  close t 44 bits rows os 82 _ (cells2_at44 t bits rows os) hr

theorem certify48 (hr : remainder t 48 bits rows os (dynamic 2) ≤
    os.length * (1/2^40 - 1/2^46)) :
    (law).real (Set.ofPred (Tilt.failure bits t 48 os)) ≤ os.length * (1/2^40) :=
  close t 48 bits rows os 46 _ (cells2_at48 t bits rows os) hr
end Circuit.Pinned
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
