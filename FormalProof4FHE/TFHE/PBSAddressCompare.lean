module
public import FormalProof4FHE.TFHE.PBSAddressReference
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Address
open Triple.Dormant
open Transport (mass partition)
variable {Ω Ξ Y : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Countable Ω]
    [MeasurableSpace Ξ] [MeasurableSingletonClass Ξ] [Countable Ξ]
    [Fintype Y] (μ : Measure Ω) (ν : Measure Ξ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (P : Ω → Prop) (f : Ω → Y) (g : Ξ → Y)

def difference (k : ℝ) :=
  ∑ y, max (mass μ P f y - k * ν.real {z | g z = y}) 0

omit [MeasurableSingletonClass Ω] [Countable Ω] [MeasurableSingletonClass Ξ] [Countable Ξ]
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
theorem nonneg (k : ℝ) : 0 ≤ difference μ ν P f g k :=
  Finset.sum_nonneg fun _ _ => le_max_right _ _

theorem compare (k : ℝ) (hk : 0 ≤ k) (B : Y → Prop) :
    μ.real {w | P w ∧ B (f w)} ≤
      k * ν.real {z | B (g z)} + difference μ ν P f g k := by
  rw [partition μ (fun w => P w ∧ B (f w)) f,partition ν (fun z => B (g z)) g,
    difference,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases hb : B y
  · have hf : mass μ (fun w => P w ∧ B (f w)) f y ≤ mass μ P f y :=
      measureReal_mono fun _ h => ⟨h.1.1,h.2⟩
    have hg : ν.real {z | g z = y} ≤ mass ν (fun z => B (g z)) g y :=
      measureReal_mono fun z h => ⟨Eq.mpr (congrArg B h) hb,h⟩
    refine hf.trans (le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hg hk)
      (le_max_left _ _)))
    exact le_of_eq (by ring)
  have he : {w | (P w ∧ B (f w)) ∧ f w = y} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ h => hb (h.2 ▸ h.1.2)
  rw [Transport.mass,he,measureReal_empty]
  exact add_nonneg (mul_nonneg hk measureReal_nonneg) (le_max_right _ _)
end Circuit.Address
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
