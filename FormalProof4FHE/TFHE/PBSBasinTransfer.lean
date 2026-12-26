module
public import FormalProof4FHE.TFHE.PBSBasinMoment
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Basin
open Triple.Dormant Double Fiber Coincide
variable {K X Y : Type} [Fintype K] [MeasurableSpace K]
  [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X]
  [MeasurableSpace Y] [MeasurableSingletonClass Y] [Fintype Y] [Nonempty Y]
  (μ : Measure K) (ν : Measure X) [IsProbabilityMeasure ν]

/-- A deterministic step on the same key. The second test is on
the transition map itself and can be estimated independently of how
the input was selected. -/
theorem compose (P : X → Prop) (f : X → Y) (g : Y → Y) {b : ℝ} (hb : 0 ≤ b) (c : ℝ) :
    Overflow.excess ν P (g ∘ f) (b*c) ≤
      Overflow.excess ν P f b + b * Overflow.excess (uniform Y) (fun _ => True) g c := by
  rw [Overflow.iff_le]
  intro B
  refine (Overflow.transfer ν P f b (fun z => B (g z))).trans ?_
  have he := Overflow.transfer (uniform Y) (fun _ => True) g c B
  simp only [true_and] at he
  rw [uniform_mean] at he
  refine (add_le_add (mul_le_mul_of_nonneg_left he hb) le_rfl).trans_eq ?_
  ring

theorem propagate (P : K → X → Prop) (f : K → X → Y) (g : K → Y → Y)
    {b : ℝ} (hb : 0 ≤ b) (c : ℝ) :
    Overflow.loss μ ν P (fun k => g k ∘ f k) (b*c) ≤
      Overflow.loss μ ν P f b + b * Overflow.loss μ (uniform Y) (fun _ _ => True) g c := by
  rw [Overflow.loss,Overflow.loss,Overflow.loss,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  refine (mul_le_mul_of_nonneg_left (compose ν (P k) (f k) (g k) hb c)
    (show 0 ≤ μ.real {k} from measureReal_nonneg)).trans_eq ?_
  ring
end Circuit.Basin
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
