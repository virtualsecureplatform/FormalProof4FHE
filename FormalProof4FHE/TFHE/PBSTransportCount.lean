module
public import FormalProof4FHE.TFHE.PBSDenseTable
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Transport
open Triple.Dormant
variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Countable Ω]
    [Fintype Y] (μ : Measure Ω) [IsFiniteMeasure μ]

def mass (P : Ω → Prop) (f : Ω → Y) (y : Y) :=
  μ.real {x | P x ∧ f x = y}

theorem partition (P : Ω → Prop) (f : Ω → Y) :
    μ.real (Set.ofPred P) = ∑ y, mass μ P f y := by
  let F := fun y => {x | P x ∧ f x = y}
  have he : Set.ofPred P = ⋃ y ∈ Finset.univ, F y := by
    ext x
    constructor
    · exact fun h => Set.mem_iUnion₂.mpr ⟨f x,Finset.mem_univ _,h,rfl⟩
    intro h
    obtain ⟨y,_,hy⟩ := Set.mem_iUnion₂.mp h
    exact hy.1
  rw [he]
  refine measureReal_biUnion_finset (f := F) ?_ (fun _ _ => (Set.to_countable _).measurableSet)
  exact fun i _ j _ h => Set.disjoint_left.mpr fun _ hi hj => h (hi.2.symm.trans hj.2)

variable {U : Type} [Fintype U] [Nonempty U]

def target (g : Ω → U → Y) (y : Y) :=
  𝔼 u, μ.real {x | g x u = y}

omit [MeasurableSingletonClass Ω] [Countable Ω] [Fintype Y] in
theorem support (P : Ω → Prop) (v : Ω → U) (g : Ω → U → Y)
    (y : Y) (h : target μ g y = 0) :
    mass μ P (fun x => g x (v x)) y = 0 := by
  have he : (∑ u, μ.real {x | g x u = y}) = 0 := by
    rw [target,Fintype.expect_eq_sum_div_card] at h
    exact (div_eq_zero_iff.mp h).resolve_right (by positivity)
  have ha := (measureReal_iUnion_fintype_le (μ := μ) (fun u => {x | g x u = y})).trans he.le
  exact le_antisymm ((measureReal_mono (fun x hx => Set.mem_iUnion.mpr
    ⟨v x, (show P x ∧ g x (v x) = y from hx).2⟩)).trans ha) measureReal_nonneg

end Circuit.Transport
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
