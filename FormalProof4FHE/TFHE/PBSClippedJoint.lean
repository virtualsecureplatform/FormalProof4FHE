module
public import FormalProof4FHE.TFHE.PBSClippedSplit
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

def reserve : ℝ := 1/2^630 + (1/2^63 + 1/2^63)

theorem start (hd : 42 ≤ d) (hu : d ≤ 55) :
    (λ₀).real {w | ¬ActiveKey (secret w.1.1) ∨ badStart t b d w.1 w.2.1 ∨ badStart t c d w.1 w.2.2} ≤
      reserve := by
  have hx : HasLaw (fun w : Edge.Runs => (w.1,w.2.1)) ((μ).prod ν) λ₀ :=
    ((MeasurePreserving.id μ).prod measurePreserving_fst).hasLaw
  have hy : HasLaw (fun w : Edge.Runs => (w.1,w.2.2)) ((μ).prod ν) λ₀ :=
    ((MeasurePreserving.id μ).prod measurePreserving_snd).hasLaw
  have hk : HasLaw (fun w : Edge.Runs => w.1.1) (uniform Secret) λ₀ :=
    (measurePreserving_fst.comp measurePreserving_fst).hasLaw
  simp only [Set.ofPred_or]
  refine (measureReal_union_le _ _).trans (add_le_add ?_
    ((measureReal_union_le _ _).trans (add_le_add ?_ ?_)))
  · exact (hk.measureReal_eq (p := fun a => ¬ActiveKey (secret a))
      ((Set.to_countable _).measurableSet)).le.trans (Precise.inactive rows)
  · exact (hx.measureReal_eq (p := fun w => badStart t b d w.1 w.2)
      ((Set.to_countable _).measurableSet)).le.trans (Merge.head rows t b hd hu)
  exact (hy.measureReal_eq (p := fun w => badStart t c d w.1 w.2)
    ((Set.to_countable _).measurableSet)).le.trans (Merge.head rows t c hd hu)

theorem joint {e : ℕ} {a v : ℝ} (hd : 42 ≤ d) (hu : d ≤ 55) (h : Mixed.witness d e)
    (ha : 0 ≤ a) (hv : 0 ≤ v) :
    (λ₀).real (Set.ofPred (Paired.failure t b c m n d)) ≤
      reserve + (Overflow.value rows t b m a + Overflow.value rows t c n v +
        (a*m + v*n + a*v) * (1/2^e)) :=
  (measureReal_mono (fun w hw => split t b c m n d hd w hw) (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add (start rows t b c d hd hu)
      (bound rows t b c m n d h ha hv)))
end Circuit.Clipped
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
