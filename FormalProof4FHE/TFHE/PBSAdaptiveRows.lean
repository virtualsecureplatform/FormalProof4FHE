module
public import FormalProof4FHE.TFHE.PBSAdaptivePath
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected
open scoped BigOperators Fin.CommRing
noncomputable section

namespace Triple
open MeasureTheory ProbabilityTheory

variable (rows : RowLaws stock)

theorem raw_law : HasLaw raw (Measure.pi (rowLaw rows)) (Native.keyLaw rows) := by
  have h : HasLaw toWords (Measure.pi (wordLaw (Measure.dirac 0) rows)) (Native.keyLaw rows) :=
    ⟨(toWords_measurable _).aemeasurable,toWords_law _ _⟩
  have (i : Slot stock) : IsProbabilityMeasure (wordLaw (Measure.dirac 0) rows i) :=
    (Measure.isProbabilityMeasure_map_iff (toWord_measurable _).aemeasurable).mpr inferInstance
  have hi : iIndepFun (fun i x => raw x i) (Native.keyLaw rows) :=
    (coords h).2.precomp (g := some) (fun _ _ he => Option.some.inj he)
  have hl (i : RowSlot) : HasLaw (fun x => raw x i) (rowLaw rows i) (Native.keyLaw rows) := by
    cases i <;> exact (coords h).1 (some _)
  have hm := fun i => (hl i).aemeasurable
  refine ⟨aemeasurable_pi_iff.mpr hm,?_⟩
  rw [hi.map_fun_eq_pi_map hm]
  exact congrArg Measure.pi (funext fun i => (hl i).map_eq)

def reserve := outputBudget stock joint.units Wide.lim.wide (1/42)
theorem sufficient : fits 51 reserve (proxyFor true) = true := by decide +kernel

variable (s : Setup stock) (t : Twiddles) (R : RingTape) (v : Vector) (j : Fin 2048)

def extreme (r : RowWords) :=
  let p := reference s v j (keyErrors r) t
  capOK p R ∧ ∀ x : Tape stock, x none = 0 → raw x = r →
    1/8 - (reserve:ℝ) ≤ |brValue p R x|

theorem fixed_tail :
    (Measure.pi (rowLaw rows)).real (Set.ofPred (extreme s t R v j)) ≤ 1/2^52 := by
  rw [← (raw_law rows).measureReal_eq (p := extreme s t R v j) ((Set.to_countable _).measurableSet)]
  have h : HasLaw (fun x : Tape stock => x none) (Measure.dirac 0) (Native.keyLaw rows) :=
    drawLaw (ν := Measure.dirac 0) rows none
  have hz : ∀ᵐ x ∂Native.keyLaw rows, x none = 0 := by
    rw [← ae_map_iff h.aemeasurable (p := fun z => z = 0) (by simp),h.map_eq]
    simp
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)).trans ((Energy.controlledWide (withRing (pilot s v) R) t
    (center s v j) positive (Measure.dirac 0) rows sufficient).trans (by norm_num))
  filter_upwards [hz] with x hx
  intro he
  have hc := he.1
  have hb := he.2 x hx rfl
  rw [raw_eq x hx] at hc hb
  refine ⟨hb,?_⟩
  simp only [Energy.over,true_and]
  exact hc

end Triple
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
