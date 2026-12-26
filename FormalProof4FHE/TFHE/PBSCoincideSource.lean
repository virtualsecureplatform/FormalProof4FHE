module
public import FormalProof4FHE.TFHE.PBSCoincidePair
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Coincide
open Triple.Dormant Double Fiber
open Merge (Key)
variable (b : Fin 1 → Bool) (k : Key)

def source (m : Inputs 1) := Merge.maskOf k (Merge.initial b k m)
def shiftPrimary (v : Vector) : Equiv.Perm (MasksIn 1) :=
  Equiv.piCongrRight fun _ =>
    (Triple.shift ⟨0,false,0,none⟩ v).prodCongr (Equiv.refl _)

theorem move_source (x : MasksIn 1) (e : Fin 1 → Word) (v : Vector) :
    source b k (shiftPrimary v x,e) = source b k (x,e) + v := by
  let c : Child := ⟨(x 0).2,Shared.Circuit.source b 0,e 0,none⟩
  funext i
  exact (Triple.shifted (withRing (secret k.1) k.2.1) c (x 0).1 v).addr_shift
    (keyErrors k.2.2.2) k.2.2.1 (some i)

theorem uniform_source (e : Fin 1 → Word) (f : Vector → ℝ) :
    (𝔼 x, f (source b k (x,e))) = 𝔼 u, f u := by
  have he (v : Vector) :
      (𝔼 x, f (source b k (x,e) + v)) = 𝔼 x, f (source b k (x,e)) := by
    refine Fintype.expect_equiv (shiftPrimary v) _ _ fun m => ?_
    rw [move_source]
  have ht (x : MasksIn 1) :
      (𝔼 v, f (source b k (x,e) + v)) = 𝔼 u, f u :=
    Fintype.expect_equiv (Equiv.addLeft (source b k (x,e))) _ _ (fun _ => rfl)
  have hc := Finset.expect_comm Finset.univ Finset.univ
    (fun v x => f (source b k (x,e) + v))
  simpa only [he,ht,Fintype.expect_const] using hc

variable (rows : RowLaws stock)

theorem law_source : MeasurePreserving (source b k) (inputLaw rows 1) (uniform Vector) := by
  refine ⟨measurable_of_countable _,?_⟩
  ext S hS
  rw [Measure.map_apply (measurable_of_countable _) hS]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  let ν := Measure.pi (fun _ : Fin 1 => operand rows)
  have hp : MeasurePreserving Prod.swap (ν.prod (uniform (MasksIn 1))) (inputLaw rows 1) :=
    Measure.measurePreserving_swap
  change (inputLaw rows 1).real {x | source b k x ∈ S} = (uniform Vector).real S
  rw [← hp.hasLaw.measureReal_eq (p := fun x => source b k x ∈ S) ((Set.to_countable _).measurableSet)]
  simp only [Prod.swap]
  rw [Merge.split ν (uniform (MasksIn 1)) (fun e x => source b k (x,e) ∈ S)]
  have hu : ∑ e, ν.real {e} = 1 := by simp
  simp only [uniform_mean,uniform_source b k _ (fun u => flag (u ∈ S)),
    ← Finset.sum_mul,hu,one_mul]
  exact (uniform_mean (fun u => u ∈ S)).symm
end Circuit.Coincide
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
