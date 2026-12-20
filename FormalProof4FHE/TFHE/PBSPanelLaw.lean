module
public import FormalProof4FHE.TFHE.PBSPanelMass
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Panel
open Triple.Dormant Nibble
/-- All masks are integrated under their original product law. -/
theorem rearrange {Q R D M E V : Type}
    [Fintype Q] [Nonempty Q] [MeasurableSpace Q] [MeasurableSingletonClass Q]
    [Fintype R] [Nonempty R] [MeasurableSpace R] [MeasurableSingletonClass R]
    [Fintype M] [Nonempty M] [MeasurableSpace M] [MeasurableSingletonClass M]
    [Fintype D] [MeasurableSpace D] [MeasurableSingletonClass D]
    [Fintype E] [MeasurableSpace E] [MeasurableSingletonClass E]
    [Fintype V] (μ : Measure D) [IsProbabilityMeasure μ]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Q → D → E → R → V → M → ℝ) (b : ℝ)
    (h : ∀ q d e, b ≤ 𝔼 r, 𝔼 v, 𝔼 m, F q d e r v m) :
    b ≤ mean (((uniform Q).prod ((uniform R).prod μ)).prod ((uniform M).prod ν))
      (fun x => 𝔼 v, F x.1.1 x.1.2.2 x.2.2 x.1.2.1 v x.2.1) := by
  simp only [prod,count]
  refine Finset.le_expect Finset.univ_nonempty fun q _ => ?_
  rw [commute μ]
  refine constant μ _ b fun d => ?_
  simp only [commute ν]
  refine constant ν _ b fun e => ?_
  refine le_trans (h q d e) ?_
  refine Finset.expect_le_expect fun r _ => ?_
  rw [Finset.expect_comm]

variable (rows : RowLaws stock) (t : Twiddles) (bits : Bits)

theorem stock_mass :
    (1 - 1/2^47) * share ≤ (stockLaw rows 28).real (Set.ofPred (event t bits)) := by
  rw [Hybrid.probability rows (n := 27)]
  exact rearrange (rowDist rows) (Measure.pi (fun _ : Fin 28 => operand rows))
    (fun q r e R V m => indicator t q r bits e R V m) _
    (fun q r e => independent_count t q r bits e)

theorem positive :
    0 < (stockLaw rows 28).real (Set.ofPred (event t bits)) :=
  lt_of_lt_of_le (mul_pos (by norm_num) share_pos) (stock_mass rows t bits)
end Circuit.Panel
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
