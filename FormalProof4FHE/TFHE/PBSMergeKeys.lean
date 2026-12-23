module
public import FormalProof4FHE.TFHE.PBSMergePairs
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Merge
open Triple.Dormant
variable {K X : Type} [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K]
  [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X]
  (μ : Measure K) [IsProbabilityMeasure μ] (ν : Measure X) [IsProbabilityMeasure ν]

theorem split (P : K → X → Prop) :
    (μ.prod ν).real {w | P w.1 w.2} =
      ∑ k, μ.real {k} * ν.real (Set.ofPred (P k)) := by
  rw [Transport.partition _ (fun w => P w.1 w.2) Prod.fst]
  refine Finset.sum_congr rfl fun k _ => ?_
  have he : {w : K × X | P w.1 w.2 ∧ w.1 = k} = {k} ×ˢ Set.ofPred (P k) := by
    ext ⟨u,x⟩
    change P u x ∧ u = k ↔ u = k ∧ P k x
    exact ⟨fun ⟨h,e⟩ => ⟨e,e ▸ h⟩,fun ⟨e,h⟩ => ⟨e.symm ▸ h,e⟩⟩
  rw [Transport.mass,he,measureReal_prod_prod]

variable {Y : Type} [Fintype Y] [Nonempty Y]
def moment (P : K → X → Prop) (f : K → X → Y) :=
  (Fintype.card Y:ℝ) * (μ.prod (ν.prod ν)).real {w | together (P w.1) (f w.1) w.2}

omit [Fintype K] [MeasurableSingletonClass K] [MeasurableSingletonClass X] [Countable X]
    [Nonempty Y] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem moment_nonneg (P : K → X → Prop) (f : K → X → Y) : 0 ≤ moment μ ν P f :=
  mul_nonneg (by positivity) measureReal_nonneg

omit [Nonempty Y] in
theorem exchange (Q : K → Y → Prop) :
    (𝔼 y, μ.real {k | Q k y}) = ∑ k, μ.real {k} * (𝔼 y, flag (Q k y)) := by
  have he (y : Y) : μ.real {k | Q k y} = ∑ k, μ.real {k} * flag (Q k y) := by
    rw [Transport.partition μ (fun k => Q k y) id]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Transport.mass,show {u | Q u y ∧ id u = k} = {u | Q k y ∧ u = k} by
      ext u; simp only [id_eq,Set.mem_ofPred_eq];by_cases h : u = k <;> simp [h]]
    by_cases h : Q k y
    · rw [flag_true h,mul_one]; simp only [h,true_and];rfl
    rw [flag_false h,mul_zero]; simp [h]
  simp only [he,Finset.expect_sum_comm,← Finset.mul_expect]

theorem comparison (P : K → X → Prop) (f : K → X → Y) (Q : K → Y → Prop) (a : ℝ) :
    2*a * (μ.prod ν).real {w | P w.1 w.2 ∧ Q w.1 (f w.1 w.2)} ≤
      moment μ ν P f + a^2 * (𝔼 y, μ.real {k | Q k y}) := by
  rw [split μ ν (fun k x => P k x ∧ Q k (f k x)),moment,
    split μ _ (fun k => together (P k) (f k)),exchange,Finset.mul_sum,
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have h := mul_le_mul_of_nonneg_left (unit ν (P k) (f k) (Q k) a)
    (show 0 ≤ μ.real {k} from measureReal_nonneg)
  convert h using 1 <;> ring
end Circuit.Merge
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
