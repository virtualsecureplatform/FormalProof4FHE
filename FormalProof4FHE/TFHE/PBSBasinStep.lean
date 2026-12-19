module
public import FormalProof4FHE.TFHE.PBSBasinTransfer
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Basin
open Triple.Dormant Double Fiber Coincide
open Merge (Frame Key state advanceState)
variable (rows : RowLaws stock) (t : Twiddles)
local notation "μ" => Merge.keys rows
variable {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X]
  (ν : Measure X) [IsProbabilityMeasure ν]

/-- No restriction on how f and the guard depend on the sampled key. -/
theorem arbitrary (P : Key → X → Prop) (f : Key → X → Frame)
    {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) :
    Overflow.loss μ ν P (fun k => advanceState t k ∘ f k) (a*c) ≤
      Overflow.loss μ ν P f a + a * (6964 / (4*c)) := by
  refine (propagate μ ν P f (advanceState t) ha c).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ?_ ha))
  exact (Overflow.square μ (uniform Frame) (fun _ _ => True) (advanceState t) hc).trans
    (div_le_div_of_nonneg_right (moment rows t) (by positivity))

variable (b : Fin 1 → Bool)
theorem step (j : ℕ) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) :
    Overflow.value rows t b (j+1) (a*c) ≤
      Overflow.value rows t b j a + a * (6964 / (4*c)) := by
  have he : state t b (j+1) = fun k => advanceState t k ∘ state t b j k := by
    funext k x
    exact Merge.transition t k b j x
  unfold Overflow.value
  rw [he]
  exact arbitrary rows t (inputLaw rows 1) (fun _ _ => True) (state t b j) ha hc
end Circuit.Basin
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
