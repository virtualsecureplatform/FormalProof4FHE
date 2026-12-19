module
public import FormalProof4FHE.TFHE.PBSThreeNand
public import FormalProof4FHE.TFHE.PBSRenewStock
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.Triple
open MeasureTheory ProbabilityTheory Words Words.Native Words.Fourier Words.Fourier.Stockham Projected
noncomputable section
set_option synthInstance.maxSize 4096

namespace Feedback
abbrev Extra := Rest × Word × Word
abbrev Path (n : ℕ) := Shared.History n × Sample
variable (rows : RowLaws stock) (n : ℕ)
def draws := (Shared.history rows n).prod (law rows)
def extraLaw := (uniform Rest).prod (pairNoise rows)
instance extraProb : IsProbabilityMeasure (extraLaw rows) := by
  unfold extraLaw pairNoise
  infer_instance

/-- Reorder existing inputs, retaining exactly one copy of the key tables. -/
def reorder : Path n ≃ Extra × Shared.StockPath n where
  toFun w := (((order false w.2.1).2,w.2.2.2.2),(gate false w.2).1,
    (gate false w.2).2.1,w.1,(gate false w.2).2.2)
  invFun
    | ((r,e),b,y,h,m,x,z) => (h,(order false).symm ((b,y,m),r),x,z,e)
  left_inv := by
    rintro ⟨h,u,x,z,e⟩
    simp [gate]
  right_inv := by
    rintro ⟨⟨r,e⟩,b,y,h,m,x,z⟩
    simp [gate]

theorem reordered : HasLaw (reorder n) ((extraLaw rows).prod (Shared.stockLaw rows n))
    (draws rows n) := by
  refine ⟨(measurable_of_countable _).aemeasurable,?_⟩
  apply Measure.ext_of_singleton
  rintro ⟨⟨r,e⟩,b,y,h,m,x,z⟩
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    show (reorder n) ⁻¹' {((r,e),b,y,h,m,x,z)} = {(reorder n).symm ((r,e),b,y,h,m,x,z)} by
      ext w; exact (reorder n).eq_symm_apply.symm]
  have hu : uniform Random {(order false).symm ((b,y,m),r)} =
      uniform (UniformGate × Rest) {((b,y,m),r)} := by
    rw [uniform_singleton,uniform_singleton,Fintype.card_congr (order false)]
  simp only [reorder,Equiv.coe_fn_symm_mk,draws,law,extraLaw,Shared.stockLaw,
    Shared.pathLaw,experiment,samples,← Set.singleton_prod_singleton,Measure.prod_prod]
  rw [hu,uniform_prod (α := UniformGate), uniform_prod (α := Base),
    uniform_prod (α := RightMask)]
  simp only [← Set.singleton_prod_singleton,Measure.prod_prod,pairNoise]
  ac_rfl

end Feedback
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.Triple
