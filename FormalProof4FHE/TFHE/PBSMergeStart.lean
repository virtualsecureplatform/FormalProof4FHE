module
public import FormalProof4FHE.TFHE.PBSMergeScreen
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Merge
open Triple.Dormant
set_option maxRecDepth 8000 in
theorem head_check : Precise.check false 55 (Verifier.power 55) 1 (1/2^63) := by decide +kernel

variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool)
    {d : ℕ}

def initialCost : ℝ := 1/2^44 + 1/2^630 + 1/2^63

theorem head (hl : 42 ≤ d) (hd : d ≤ 55) :
    ((keys rows).prod (inputLaw rows 1)).real {w | ¬good t b d w.1 w.2 0} ≤ 1/2^63 := by
  have h := Precise.certified b rows t head_check (chain 1)
    ((Chronology.size 0 (chain 1)).trans (by simp [chain]))
  rw [experiment rows _] at h
  push_cast at h
  refine (measureReal_mono ?_).trans h
  intro w hw
  exact (missed t b (by decide : 42 ≤ 55) w.1 w.2 1).mpr
    ⟨0,by decide,fun hg => hw (Radius.shrink (by omega : 0 < d) hd hg)⟩

theorem start {g : ℕ} (hd : 42 ≤ d) (hu : d ≤ 55) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t d (chain (g+1)))) ≤
      initialCost + ∑ i ∈ Finset.range g,
        ((keys rows).prod (inputLaw rows 1)).real (Set.ofPred (incident t b d i)) := by
  let μ := (keys rows).prod (inputLaw rows 1)
  have hk : μ.real {w | exceptional w.1.1} ≤ 1/2^44 + 1/2^630 := by
    have hp : HasLaw (fun w : Key × Inputs 1 => w.1.1) (uniform Secret) μ :=
      (measurePreserving_fst.comp measurePreserving_fst).hasLaw
    rw [hp.measureReal_eq (p := exceptional) ((Set.to_countable _).measurableSet)]
    exact secret_bound rows
  rw [experiment]
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
    (add_le_add ((measureReal_union_le _ _).trans (add_le_add hk (head rows t b hd hu)))
      (measureReal_biUnion_finset_le _ _)))
  intro w hw
  by_cases h : exceptional w.1.1 ∨ ¬good t b d w.1 w.2 0
  · exact Or.inl h
  obtain ⟨i,hi,hs⟩ := step_fail t b d w.1 w.2 g (not_or.mp h).1 (not_not.mp (not_or.mp h).2)
    ((missed t b hd w.1 w.2 _).mp hw)
  exact Or.inr (Set.mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr hi,hs⟩)
end Circuit.Merge
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
