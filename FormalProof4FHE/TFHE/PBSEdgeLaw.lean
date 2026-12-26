module
public import FormalProof4FHE.TFHE.PBSEdgeSeparate
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Edge
open Triple.Dormant Double Fiber
def rearrange : Noise × Table × Step ≃ Runs where
  toFun w := join w.2.1 w.1 w.2.2
  invFun w := ((w.1.2.2.2,w.2.1.2,w.2.2.2),(w.1.1,w.1.2.1),w.1.2.2.1,w.2.1.1,w.2.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

variable (rows : RowLaws stock)
def noises := (rowDist rows).prod ((Measure.pi (fun _ : Fin 1 => operand rows)).prod
  (Measure.pi (fun _ : Fin 1 => operand rows)))

instance : IsProbabilityMeasure (noises rows) := by unfold noises; infer_instance

theorem perm_law : HasLaw rearrange
    ((Merge.keys rows).prod ((inputLaw rows 1).prod (inputLaw rows 1)))
    ((noises rows).prod ((uniform Table).prod (uniform Step))) := by
  refine ⟨(measurable_of_countable _).aemeasurable,?_⟩
  apply Measure.ext_of_singleton
  rintro ⟨⟨q,R,W,x⟩,⟨u,e⟩,v,f⟩
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    show rearrange ⁻¹' {((q,R,W,x),(u,e),v,f)} = {rearrange.symm ((q,R,W,x),(u,e),v,f)} by
      ext a; exact rearrange.eq_symm_apply.symm]
  rw [uniform_prod (α := Secret) (β := RingTape),uniform_prod (α := SwitchMasks)
    (β := MasksIn 1 × MasksIn 1),uniform_prod (α := MasksIn 1) (β := MasksIn 1)]
  rw [show rearrange.symm ((q,R,W,x),(u,e),v,f) = ((x,e,f),(q,R),W,u,v) by rfl]
  simp only [noises,Merge.keys,inputLaw,law,dist,
    ← Set.singleton_prod_singleton,Measure.prod_prod]
  ac_rfl

set_option exponentiation.threshold 8192 in
theorem separate_bound (t : Twiddles) (b : Fin 1 → Bool) :
    ((Merge.keys rows).prod ((inputLaw rows 1).prod (inputLaw rows 1))).real
      (Set.ofPred (separate t b)) ≤ 1/2^6930 := by
  rw [← (perm_law rows).measureReal_eq (p := separate t b)
    ((Set.to_countable _).measurableSet)]
  apply Gates.average _ _ (by positivity)
  intro n
  apply Gates.average _ _ (by positivity)
  intro k
  rw [uniform_mean]
  exact account t b k n
end Circuit.Edge
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
