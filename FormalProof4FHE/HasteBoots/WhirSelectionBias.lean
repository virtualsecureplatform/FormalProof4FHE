module
public import FormalProof4FHE.HasteBoots.WhirLogSelection

@[expose] public section
/-! Compare adaptive selection with an independent verifier by grouping
all selector paths that can fail on the same verification log. -/
namespace FormalProof4FHE.HasteBoots.WhirSelectionBias
open InputIndexedOracle NativeTranscript ObservationReplay MeasureTheory
open WhirLogSelection (Trace Case seen chosen record families fixed failure)
open WhirSharedMachine (shared)
open WhirAuxFinish (cell cell_eq)
open WhirPreludeCases (tape logs)
open OracleProgram (run)
open scoped Classical
noncomputable section

variable (pick : OracleProgram.Program Case)

def possible := (families pick).biUnion id

def paths (r : Trace) :=
  (logs (record pick)).filter fun l => r ∈ (chosen pick l).residual

/-- Membership asks about the selected verifier's failure set. It
does not require that the current oracle actually produces this log. -/
def eligible (r : Trace) : Set World :=
  {w | r ∈ (run pick (shared w)).run.1.residual}

theorem group (f : Trace → Trace → ENNReal) :
    (∑ l ∈ logs (record pick), ∑ r ∈ (chosen pick l).residual, f l r) =
      ∑ r ∈ possible pick, ∑ l ∈ paths pick r, f l r := by
  simp only [paths,Finset.sum_filter]
  rw [Finset.sum_comm (s := possible pick)]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [← Finset.sum_filter]
  have eq : (possible pick).filter (fun r => r ∈ (chosen pick l).residual) =
      (chosen pick l).residual := by
    ext r
    exact Finset.mem_filter.trans (and_iff_right_of_imp fun hr =>
      Finset.mem_biUnion.mpr ⟨_,Finset.mem_image.mpr ⟨l,hl,rfl⟩,hr⟩)
  rw [eq]

theorem eligible_mass (μ : Measure World) (r : Trace) :
    μ (eligible pick r) = ∑ l ∈ paths pick r, μ (cell l) := by
  have eq := WhirLogSelection.partition pick (μ.restrict (eligible pick r))
  rw [Measure.restrict_apply_univ] at eq
  rw [eq,paths,Finset.sum_filter]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [Measure.restrict_apply (show MeasurableSet (cell l) from assignment_measurable _ _)]
  split
  next h =>
    rw [Set.inter_eq_self_of_subset_left]
    intro w hw
    change r ∈ (run pick (shared w)).run.1.residual
    rw [fixed pick l hl w hw]
    exact h
  next h =>
    have dis : Disjoint (cell l) (eligible pick r) := by
      refine Set.disjoint_left.mpr fun w hw m => h ?_
      rw [← fixed pick l hl w hw]
      exact m
    rw [Set.disjoint_iff_inter_eq_empty.mp dis,measure_empty]

theorem eligible_eq (r : Trace) :
    eligible pick r = ⋃ l ∈ paths pick r, cell l := by
  ext w
  constructor
  · intro h
    have ok : (run (record pick) (shared w)).run.1 = some (run pick (shared w)).run.1 := by
      rw [WhirLogSelection.recorded]
    have mem := WhirPreludeCases.success (p := record pick) (w := w) ok
    have hw : w ∈ cell (run (record pick) (shared w)).run.2 := by
      rw [cell_eq _ _ mem]
      exact rfl
    refine Set.mem_iUnion₂.mpr ⟨_,Finset.mem_filter.mpr ⟨mem,?_⟩,hw⟩
    rw [← fixed pick _ mem w hw]
    exact h
  · intro h
    obtain ⟨l,m,hw⟩ := Set.mem_iUnion₂.mp h
    obtain ⟨hl,hr⟩ := Finset.mem_filter.mp m
    change r ∈ (run pick (shared w)).run.1.residual
    rwa [fixed pick l hl w hw]

theorem measurable (r : Trace) : MeasurableSet (eligible pick r) := by
  rw [eligible_eq]
  exact MeasurableSet.biUnion (Finset.countable_toSet _) fun _ _ => assignment_measurable _ _

theorem mass (μ : Measure World) :
    μ (failure pick) = ∑ r ∈ possible pick, μ (eligible pick r ∩ cell r) := by
  rw [WhirLogSelection.mass,group]
  refine Finset.sum_congr rfl fun r _ => ?_
  have eq := eligible_mass pick (μ.restrict (cell r)) r
  rw [Measure.restrict_apply' (show MeasurableSet (cell r) from assignment_measurable _ _)] at eq
  rw [eq]
  exact Finset.sum_congr rfl fun l _ =>
    (Measure.restrict_apply (show MeasurableSet (cell l) from assignment_measurable _ _)).symm

theorem baseline (μ : Measure World) (ρ : ENNReal) :
    (∑ r ∈ possible pick, μ (eligible pick r) * ρ * law (cell r)) ≤
      μ Set.univ * ρ * (1 / 2^80) := by
  simp only [eligible_mass,Finset.sum_mul]
  rw [← group pick (fun l r => μ (cell l) * ρ * law (cell r)),
    WhirLogSelection.partition pick μ,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [← Finset.mul_sum,← WhirLogSelection.Case.mass]
  exact mul_le_mul_right (chosen pick l).risk _

/-- Positive differences are taken after pooling selector histories. -/
def excess (μ : Measure World) (ρ : ENNReal) :=
  ∑ r ∈ possible pick,
    (μ (eligible pick r ∩ cell r) - μ (eligible pick r) * ρ * law (cell r))

theorem transfer (μ : Measure World) (ρ : ENNReal) :
    μ (failure pick) ≤ μ Set.univ * ρ * (1 / 2^80) + excess pick μ ρ := by
  refine le_trans ?_ (add_le_add_left (baseline pick μ ρ) _)
  rw [mass,excess,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro r _
  rw [add_comm]
  exact le_tsub_add

theorem sharper (μ : Measure World) (ρ : ENNReal) :
    excess pick μ ρ ≤ WhirLogSelection.excess pick μ ρ := by
  rw [excess,WhirLogSelection.excess,group]
  apply Finset.sum_le_sum
  intro r _
  have eq := eligible_mass pick (μ.restrict (cell r)) r
  rw [Measure.restrict_apply' (show MeasurableSet (cell r) from assignment_measurable _ _)] at eq
  rw [eq,eligible_mass,Finset.sum_mul,Finset.sum_mul,tsub_le_iff_right,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro l _
  rw [Measure.restrict_apply (show MeasurableSet (cell l) from assignment_measurable _ _)]
  exact le_tsub_add

/-- Replay a candidate verification log while keeping every other
coordinate of the selector's oracle unchanged. -/
def force (r : Trace) (w : World) : World :=
  fun c => if c ∈ seen r then tape r c else w c

theorem force_measurable (r : Trace) : Measurable (force r) := by
  apply measurable_pi_iff.mpr
  intro c
  by_cases h : c ∈ seen r
  · simpa only [force,ite_eq_left h] using
      (measurable_const : Measurable (fun _ : World => tape r c))
  · simpa only [force,ite_eq_right h] using
      (measurable_pi_apply c : Measurable (fun w : World => w c))

theorem force_mem (r : Trace) (w : World) : force r w ∈ cell r :=
  fun _ hc => ite_eq_left hc

theorem pair (l r : Trace) :
    law (cell l ∩ cell r) = law (force r ⁻¹' cell l) * law (cell r) := by
  rw [WhirLogSelection.joint]
  split
  next h =>
    obtain ⟨u,left,right⟩ := h
    have eq : force r ⁻¹' cell l = assignment (seen l \ seen r) (tape l) := by
      ext w
      constructor
      · intro yes c hc
        obtain ⟨hl,hr⟩ := Finset.mem_sdiff.mp hc
        exact (show force r w c = w c from ite_eq_right hr).symm.trans (yes c hl)
      · intro yes c hc
        by_cases hr : c ∈ seen r
        · exact ((force_mem r w c hr).trans (right c hr).symm).trans (left c hc)
        · exact (show force r w c = w c from ite_eq_right hr).trans
            (yes c (Finset.mem_sdiff.mpr ⟨hc,hr⟩))
    have size : (seen l ∪ seen r).card = (seen l \ seen r).card + (seen r).card := by
      rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint,Finset.sdiff_union_self_eq_union]
    rw [eq,assignment_mass,cell,assignment_mass,size,pow_add]
    rfl
  next h =>
    have eq : force r ⁻¹' cell l = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp fun ⟨w,hw⟩ => h ⟨force r w,hw,force_mem r w⟩
    rw [eq,measure_empty,zero_mul]

/-- The exact joint term uses the probability of selecting any case
that can fail on r after imposing the bytes of r. -/
theorem condition (r : Trace) :
    law (eligible pick r ∩ cell r) =
      law (force r ⁻¹' eligible pick r) * law (cell r) := by
  have a := eligible_mass pick (law.restrict (cell r)) r
  rw [Measure.restrict_apply' (show MeasurableSet (cell r) from assignment_measurable _ _)] at a
  have b := eligible_mass pick (law.map (force r)) r
  rw [Measure.map_apply (force_measurable r) (measurable pick r)] at b
  rw [a,b,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  have meas : MeasurableSet (cell l) := assignment_measurable _ _
  rw [Measure.restrict_apply meas,Measure.map_apply (force_measurable r) meas,pair]

theorem exact_risk :
    law (failure pick) =
      ∑ r ∈ possible pick, law (force r ⁻¹' eligible pick r) * law (cell r) := by
  rw [mass]
  exact Finset.sum_congr rfl fun r _ => condition pick r

/-- Only a one-way change matters. Imposing the byte recorded in r
must be capable of adding r to the selected failure set. -/
def influential (r : Trace) :=
  (seen r).filter fun c => ∃ w : World, w ∉ eligible pick r ∧
    Function.update w c (tape r c) ∈ eligible pick r

def impose (r : Trace) (s : Finset Coordinate) (w : World) : World :=
  fun c => if c ∈ s then tape r c else w c

theorem prune (r : Trace) (w : World) (s : Finset Coordinate)
    (inside : s ⊆ seen r) (h : impose r s w ∈ eligible pick r) :
    impose r (s ∩ influential pick r) w ∈ eligible pick r := by
  suffices peel : ∀ t : Finset Coordinate, t ⊆ seen r →
      Disjoint t (influential pick r) →
      impose r (t ∪ (s ∩ influential pick r)) w ∈ eligible pick r →
      impose r (s ∩ influential pick r) w ∈ eligible pick r by
    apply peel (s \ influential pick r) (Finset.sdiff_subset.trans inside) Finset.sdiff_disjoint
    rwa [Finset.sdiff_union_inter]
  intro t
  induction t using Finset.induction_on with
  | empty => simp
  | @insert c t _ ih =>
    intro sub dis hit
    have rest := (Finset.insert_subset_iff.mp sub).2
    obtain ⟨no,d⟩ := Finset.disjoint_insert_left.mp dis
    apply ih rest d
    by_contra miss
    apply no
    refine Finset.mem_filter.mpr ⟨(Finset.insert_subset_iff.mp sub).1,_,miss,?_⟩
    have eq : Function.update (impose r (t ∪ (s ∩ influential pick r)) w) c (tape r c) =
        impose r (insert c t ∪ (s ∩ influential pick r)) w := by
      funext a
      by_cases same : a = c
      · subst a
        simp [impose]
      simp [impose,same]
    rwa [eq]

theorem project (r : Trace) :
    force r ⁻¹' eligible pick r ⊆ impose r (influential pick r) ⁻¹' eligible pick r := by
  intro w h
  have hit := prune pick r w (seen r) (Finset.Subset.refl _) h
  have sub : influential pick r ⊆ seen r := Finset.filter_subset _ _
  rw [Finset.inter_eq_right.mpr sub] at hit
  exact hit

theorem cost (r l : Trace) (s : Finset Coordinate) (k : ℕ)
    (small : (seen l ∩ s).card ≤ k) :
    law (impose r s ⁻¹' cell l) ≤ law (cell l) * (256 : ENNReal)^k := by
  have sub : impose r s ⁻¹' cell l ⊆ assignment (seen l \ s) (tape l) := by
    intro w h c hc
    obtain ⟨yes,no⟩ := Finset.mem_sdiff.mp hc
    exact (show impose r s w c = w c from ite_eq_right no).symm.trans (h c yes)
  refine (measure_mono sub).trans ?_
  refine le_trans (b := law (cell l) * (256 : ENNReal)^(seen l ∩ s).card) ?_
    (mul_le_mul_right (pow_le_pow_right₀ (by norm_num) small) _)
  rw [cell,assignment_mass,assignment_mass]
  change _ ≤ (256 : ENNReal)⁻¹ ^ (seen l).card * _
  rw [← Finset.card_sdiff_add_card_inter (seen l) s,pow_add,mul_assoc,← mul_pow,
    ENNReal.inv_mul_cancel (by norm_num) (by finiteness),one_pow,mul_one]

/-- Charge the intersection with the selector path, not the union
of influential coordinates across all possible selector executions. -/
theorem local_bound (r : Trace) (k : ℕ)
    (small : ∀ l ∈ paths pick r, (seen l ∩ influential pick r).card ≤ k) :
    law (force r ⁻¹' eligible pick r) ≤ law (eligible pick r) * (256 : ENNReal)^k := by
  refine (measure_mono (project pick r)).trans ?_
  rw [eligible_mass,Finset.sum_mul,eligible_eq,Set.preimage_iUnion]
  simp only [Set.preimage_iUnion]
  exact (measure_biUnion_finset_le (paths pick r)
    (fun l => impose r (influential pick r) ⁻¹' cell l)).trans
    (Finset.sum_le_sum fun l hl => cost r l _ k (small l hl))

theorem risk (k : ℕ) (small : ∀ r ∈ possible pick, ∀ l ∈ paths pick r,
    (seen l ∩ influential pick r).card ≤ k) :
    law (failure pick) ≤ (256 : ENNReal)^k * (1 / 2^80) := by
  have bound := baseline pick law (256^k)
  rw [measure_univ,one_mul] at bound
  rw [exact_risk]
  exact (Finset.sum_le_sum fun r hr =>
    mul_le_mul_left (local_bound pick r k (small r hr)) _).trans bound

theorem stable (safe : ∀ r ∈ possible pick, ∀ w : World, ∀ c ∈ seen r,
    Function.update w c (tape r c) ∈ eligible pick r → w ∈ eligible pick r) :
    law (failure pick) ≤ 1 / 2^80 := by
  have empty (r : Trace) (hr : r ∈ possible pick) : influential pick r = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro c hc
    obtain ⟨mem,w,no,yes⟩ := Finset.mem_filter.mp hc
    exact no (safe r hr w c mem yes)
  simpa using risk pick 0 (fun r hr _ _ => by simp [empty r hr])

/-- A joint test can use cancellations between selector paths even
when individual bytes can affect the decision. -/
theorem balanced (safe : ∀ r ∈ possible pick,
    law (force r ⁻¹' eligible pick r) ≤ law (eligible pick r)) :
    law (failure pick) ≤ 1 / 2^80 := by
  have bound := baseline pick law 1
  simp only [measure_univ,one_mul,mul_one] at bound
  rw [exact_risk]
  exact (Finset.sum_le_sum fun r hr => mul_le_mul_left (safe r hr) _).trans bound

/-- Charge only changes that add the candidate failed log. -/
theorem gains :
    law (failure pick) ≤ 1 / 2^80 +
      ∑ r ∈ possible pick, law ((force r ⁻¹' eligible pick r) \ eligible pick r) * law (cell r) := by
  have bound := baseline pick law 1
  simp only [measure_univ,one_mul,mul_one] at bound
  refine le_trans ?_ (add_le_add_left bound _)
  rw [exact_risk,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro r _
  rw [← add_mul]
  apply mul_le_mul_left
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro w hw
  by_cases yes : w ∈ eligible pick r
  · exact Or.inl yes
  · exact Or.inr ⟨hw,yes⟩

/-- Recover the reverse implication of the log cover pointwise,
including on response functions of zero probability. -/
theorem covered_iff (c : Case) (w : World) :
    w ∈ c.missed ↔ ∃ r ∈ c.residual, w ∈ cell r := by
  refine ⟨c.cover w,?_⟩
  rintro ⟨r,mem,hw⟩
  let _ := c.nz
  let p := WhirGuardedWitness.verifier c.l c.z c.pow18 c.d c.budget c.fuel c.attempts c.mode
    c.reg c.ctx c.left c.right c.x c.y c.lc c.rc
  have eq : (run p (shared w)).run.2 = r := c.trace_eq r mem w hw
  have hit : r ∈ logs p := (Finset.mem_filter.mp mem).1
  obtain ⟨v,a,hv⟩ := WhirPreludeCases.realized.mp hit
  have agree := (OracleProgram.run_replay p).truthful (shared w)
  rw [eq] at agree
  have truth : Agrees (shared w) (run p (shared v)).run.2 := by
    rw [hv]
    exact agree
  have same := (OracleProgram.run_replay p).replay _ _ truth
  refine ⟨?_,?_⟩
  · change (run p (shared w)).run.1 ≠ none
    rw [same,hv]
    simp
  · change WhirLogWitness.recover c.l c.z c.pow18 c.d c.budget c.fuel c.attempts c.mode
      c.reg c.ctx c.left c.right c.x c.y c.lc c.rc (run p (shared w)).run.2 = none
    rw [eq]
    exact (Finset.mem_filter.mp mem).2

/-- Extra adaptive queries may refine the chosen case. Only the trace
actually returned by the refinement needs to be preserved on failure. -/
theorem refine_failure (later : Case → OracleProgram.Program Case)
    (preserve : ∀ (w : World) (c : Case),
      let next := (run (later c) (shared w)).run.1
      next.trace w ∈ next.residual → next.trace w ∈ c.residual) :
    failure (OracleProgram.bind pick later) ⊆ failure pick := by
  intro w h
  let c := (run pick (shared w)).run.1
  let next := (run (later c) (shared w)).run.1
  have bad : w ∈ next.missed := by
    change w ∈ (run (OracleProgram.bind pick later) (shared w)).run.1.missed at h
    rw [OracleProgram.run_bind,ObservationReplay.run_bind] at h
    exact h
  obtain ⟨r,mem,hit⟩ := next.cover w bad
  have eq := next.trace_eq r mem w hit
  subst r
  exact (covered_iff c w).mpr ⟨_,preserve w c mem,hit⟩

/-- Appending arbitrary oracle work and discarding its result leaves
the entire event unchanged, even for a nonideal shared oracle. -/
theorem discard {A : Type} (probe : Case → OracleProgram.Program A) :
    failure (OracleProgram.bind pick fun c =>
      OracleProgram.bind (probe c) fun _ => .pure c) = failure pick := by
  ext w
  simp only [WhirLogSelection.failure,Set.mem_ofPred_eq,OracleProgram.run_bind,ObservationReplay.run_bind,
    OracleProgram.run]
  rfl

end
end FormalProof4FHE.HasteBoots.WhirSelectionBias
