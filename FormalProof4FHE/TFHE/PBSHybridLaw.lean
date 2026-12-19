module
public import FormalProof4FHE.TFHE.PBSHybridSum
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Hybrid
open Triple.Dormant
open Merge (Frame)
open Response (attach)
open Shared.Circuit (push)
variable (t : Twiddles) (d : ℕ) (k : Response.Fixed)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
local notation "ν" => inputLaw rows (n+1)
local notation "μ" => Merge.keys rows

abbrev Base (n : ℕ) := Response.Fixed × Inputs (n+1)
def base (n : ℕ) := (Response.fixedLaw rows).prod (inputLaw rows (n+1))
instance (n : ℕ) : IsProbabilityMeasure (base rows n) := by unfold base;infer_instance

def assemble (n : ℕ) : Base n × SwitchMasks ≃ Merge.Key × Inputs (n+1) where
  toFun w := (attach w.1.1 w.2,w.1.2)
  invFun w := (((w.1.1,w.1.2.1,w.1.2.2.2),w.2),w.1.2.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

theorem distribution (n : ℕ) :
    HasLaw (assemble n) ((Merge.keys rows).prod (inputLaw rows (n+1)))
      ((base rows n).prod (uniform SwitchMasks)) := by
  refine ⟨(measurable_of_countable _).aemeasurable,?_⟩
  apply Measure.ext_of_singleton
  rintro ⟨⟨q,R,W,r⟩,x⟩
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    show assemble n ⁻¹' {((q,R,W,r),x)} = {(assemble n).symm ((q,R,W,r),x)} by
      ext a; exact (assemble n).eq_symm_apply.symm]
  rw [show (assemble n).symm ((q,R,W,r),x) = (((q,R,r),x),W) by rfl]
  simp only [base,Response.fixedLaw,Merge.keys,law,dist,
    ←Set.singleton_prod_singleton,Measure.prod_prod]
  ac_rfl

def mean {n : ℕ} (f : Base n → ℝ) :=
  ∑ a, (base rows n).real {a} * f a

def batch (x : Base n) (W : SwitchMasks) : Batch (n+1) :=
  Merge.plug (assemble n (x,W))

theorem probability (P : Batch (n+1) → Prop) :
    (stockLaw rows (n+1)).real (Set.ofPred P) =
      mean rows fun x : Base n => 𝔼 W, flag (P (batch x W)) := by
  rw [Merge.experiment,←(distribution rows n).measureReal_eq
    (p := fun w => P (Merge.plug w)) ((Set.to_countable _).measurableSet)]
  change ((base rows n).prod (uniform SwitchMasks)).real {w | P (batch w.1 w.2)} = _
  rw [Merge.split _ _ (fun x W => P (batch x W))]
  simp only [mean,uniform_mean]
end Circuit.Hybrid
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
