module
public import FormalProof4FHE.HasteBoots.WhirAcceptTransfer

@[expose] public section
/-! Compare only the distinct bytes of an accepting trace. A product
of conditional likelihood ratios allows increases and decreases on
the same trace to cancel. Zero-mass prefixes need no positivity premise. -/
namespace FormalProof4FHE.HasteBoots.WhirPathFactor
open InputIndexedOracle NativeTranscript ObservationReplay MeasureTheory
open WhirByteTransfer (Edge steps included order order_set path)
open WhirAcceptTransfer (accepted flagged event)
open WhirPacketMass (weight)
open WhirExtractionReplay (cell)
open WhirForkExecution (Check)
open WhirLogSelection (Trace)
open WhirPreludeCases (tape)
open scoped Classical
noncomputable section

variable (μ : Measure World) [IsProbabilityMeasure μ]

def ratio (e : Edge) := μ e.2.1 / μ e.2.2 * 256

theorem chain (w : World) (cs : List Coordinate) (nd : cs.Nodup) :
    μ (assignment cs.toFinset w) =
      (∏ e ∈ steps w cs, ratio μ e) * law (assignment cs.toFinset w) := by
  induction cs with
  | nil =>
    have empty : assignment ∅ w = Set.univ := by ext; simp [assignment]
    simp [steps,empty]
  | cons c cs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    let a := assignment cs.toFinset w
    let b := assignment (insert c cs.toFinset) w
    let e : Edge := (c,b,a)
    have new : e ∉ steps w cs := fun h => fresh (included w cs e h).1
    have eq : μ b / μ a * μ a = μ b := by
      by_cases zero : μ a = 0
      · have sub : b ⊆ a := fun _ h x m => h x (Finset.mem_insert_of_mem m)
        have z : μ b = 0 := bot_unique ((measure_mono sub).trans zero.le)
        rw [zero,mul_zero,z]
      exact ENNReal.div_mul_cancel zero (measure_ne_top _ _)
    rw [List.toFinset_cons,steps,Finset.prod_insert new,
      fresh_assignment_mass _ _ _ (by simpa using fresh)]
    change μ b = ((μ b / μ a * 256) * _) * ((256 : ENNReal)⁻¹ * law a)
    calc
      μ b = μ b / μ a * μ a := eq.symm
      _ = (μ b / μ a * (256 * (256 : ENNReal)⁻¹)) *
          ((∏ e ∈ steps w cs, ratio μ e) * law a) := by
        rw [ENNReal.mul_inv_cancel (by norm_num) (by finiteness),mul_one]
        exact congrArg (fun x => μ b / μ a * x) (ih tail)
      _ = _ := by ac_rfl

def factor (l : Trace) := ∏ e ∈ path l, ratio μ e

theorem exact (l : Trace) : μ (cell l) = factor μ l * weight l := by
  have h := chain μ (tape l) (order l) (List.nodup_dedup _)
  rw [order_set,assignment_mass] at h
  exact h

variable {A : Type} (p : Check A)

def heavy (ρ : ENNReal) :=
  ⋃ l ∈ (accepted p).filter (fun l => ρ < factor μ l), cell l

omit [IsProbabilityMeasure μ] in
theorem heavy_mass (ρ : ENNReal) :
    μ (heavy μ p ρ) = ∑ l ∈ (accepted p).filter (fun l => ρ < factor μ l), μ (cell l) := by
  apply measure_biUnion_finset
  · intro l hl r hr
    exact WhirAcceptTransfer.sep p (Finset.mem_filter.mp hl).1 (Finset.mem_filter.mp hr).1
  · exact fun _ _ => assignment_measurable _ _

theorem transfer (bad : A → Prop) (ρ cap : ENNReal) (ideal : law (event p bad) ≤ cap) :
    μ (event p bad) ≤ ρ * cap + μ (heavy μ p ρ) := by
  rw [WhirAcceptTransfer.mass p bad] at ideal ⊢
  rw [heavy_mass,← Finset.sum_filter_add_sum_filter_not (flagged p bad)
    (fun l => ρ < factor μ l) (fun l => μ (cell l)),add_comm]
  apply add_le_add
  · refine le_trans ?_ (mul_le_mul_right ideal ρ)
    rw [Finset.mul_sum]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset (Finset.filter_subset (fun l => ¬ ρ < factor μ l) (flagged p bad)))
    apply Finset.sum_le_sum
    intro l hl
    have le := le_of_not_gt (Finset.mem_filter.mp hl).2
    rw [exact μ l,cell,assignment_mass]
    exact mul_le_mul_left le _
  · apply Finset.sum_le_sum_of_subset
    intro l hl
    obtain ⟨m,h⟩ := Finset.mem_filter.mp hl
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp m).1,h⟩

theorem ideal (l : Trace) : factor law l = 1 := by
  have h := exact law l
  have eq : law (cell l) = weight l := assignment_mass _ _
  have pos : weight l ≠ 0 := pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by finiteness))
  have fin : weight l ≠ ⊤ := eq ▸ measure_ne_top _ _
  apply (ENNReal.mul_left_inj pos fin).mp
  rw [one_mul,← h,eq]

theorem empty : heavy law p 1 = ∅ := by
  simp [heavy,ideal]

end
end FormalProof4FHE.HasteBoots.WhirPathFactor
