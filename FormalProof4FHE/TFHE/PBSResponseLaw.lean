module
public import FormalProof4FHE.TFHE.PBSResponseEntry
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Response
open Triple.Dormant
open Merge (Key Frame state advanceState result good)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool)
local notation "μ" => Merge.keys rows
local notation "ν" => inputLaw rows 1

def fixedLaw := (uniform Secret).prod ((uniform RingTape).prod (rowDist rows))

instance prob : IsProbabilityMeasure (fixedLaw rows) := by unfold fixedLaw;infer_instance

def unpair : Fixed × SwitchMasks ≃ Key where
  toFun w := attach w.1 w.2
  invFun k := ((k.1,k.2.1,k.2.2.2),k.2.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

theorem distribution :
    HasLaw unpair μ ((fixedLaw rows).prod (uniform SwitchMasks)) := by
  refine ⟨(measurable_of_countable _).aemeasurable,?_⟩
  apply Measure.ext_of_singleton
  rintro ⟨q,R,W,x⟩
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    show unpair ⁻¹' {(q,R,W,x)} = {unpair.symm (q,R,W,x)} by
      ext a; exact unpair.eq_symm_apply.symm]
  rw [show unpair.symm (q,R,W,x) = ((q,R,x),W) by rfl]
  simp only [fixedLaw,Merge.keys,law,dist,←Set.singleton_prod_singleton,Measure.prod_prod]
  ac_rfl

def mean (f : Fixed → ℝ) := ∑ k, (fixedLaw rows).real {k} * f k

theorem sum_eq (f : Key → ℝ) :
    (∑ k, (μ).real {k} * f k) = mean rows (fun k => 𝔼 W, f (attach k W)) := by
  rw [←Equiv.sum_comp unpair]
  rw [← Finset.univ_product_univ,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Fintype.expect_eq_sum_div_card,Finset.sum_div,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro W _
  have he : (μ).real {unpair (k,W)} =
      (fixedLaw rows).real {k} * (uniform SwitchMasks).real {W} := by
    rw [←measureReal_prod_prod,Set.singleton_prod_singleton]
    have h := (distribution rows).measureReal_eq (p := fun v => v = unpair (k,W))
      ((Set.to_countable _).measurableSet)
    simp only [Equiv.apply_eq_iff_eq] at h
    exact h.symm
  rw [he,show (uniform SwitchMasks).real {W} = 1/(Fintype.card SwitchMasks:ℝ) by
    rw [measureReal_def,uniform_singleton,ENNReal.toReal_inv,ENNReal.toReal_natCast,one_div]]
  change _ * f (attach k W) = _
  ring
end Circuit.Response
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
