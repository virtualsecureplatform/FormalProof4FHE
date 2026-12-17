module
public import FormalProof4FHE.HasteBoots.WhirHonestWorkPrior

@[expose] public section
/-! Joint WHIR trials restricted to an event determined by the stopped history. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWorkConditional
open MeasureTheory ProbabilityTheory InputIndexedOracle WhirMachinePrefixes
open OracleHistoryCharge ObservationReplay NativeTranscript WhirJointQueries
noncomputable section
variable {bits : ℕ}

theorem adaptive (ρ : Coordinate → Coordinate) (inj : Function.Injective ρ)
    {A : Type} {past : World → Execution A} (replay : Replayable past)
    (B : Set World) (known : ∀ u v, (past v).run = (past u).run → (v ∈ B ↔ u ∈ B))
    (x y : Log A → Input) (t cut : ℕ) (fits : bits ≤ 64)
    (allowed : Log A → Finset (Fin (2^bits))) (n : ℕ)
    (cap : ∀ w, (allowed (past w).run).card ≤ n) :
    law (B ∩ {w | (∀ i, ρ (coord (x (past w).run) (y (past w).run) t i) ∉ footprint (past w).run.2) ∧
      success cut (allowed (past w).run)
        (observe (x (past w).run) (y (past w).run) t (fun c => w (ρ c)))}) ≤
      law B * ENNReal.ofReal (budget cut t bits n : ℝ) := by
  let _inst := histories_countable replay
  let e := {w | (∀ i, ρ (coord (x (past w).run) (y (past w).run) t i) ∉ footprint (past w).run.2) ∧
      success cut (allowed (past w).run)
        (observe (x (past w).run) (y (past w).run) t (fun c => w (ρ c)))}
  let b := ENNReal.ofReal (budget cut t bits n : ℝ)
  have localBound (h : Histories past) : law (fiber past h ∩ e) ≤ law (fiber past h) * b := by
    obtain ⟨h,w,rfl⟩ := h
    unfold fiber
    rw [fiber_eq_assignment replay w]
    by_cases hu : ∀ i, ρ (coord (x (past w).run) (y (past w).run) t i) ∉ footprint (past w).run.2
    · refine (measure_mono ?_).trans ((fresh_joint ρ inj _ _ t cut fits
        (allowed (past w).run) _ w hu).trans ?_)
      · rintro v ⟨ha,hv⟩
        have same := replay_of_same replay w v ha
        exact ⟨ha, by simpa only [same, Set.mem_ofPred_eq] using hv.2⟩
      · apply mul_le_mul_of_nonneg_left _ bot_le
        apply WhirRomSecurity.ofReal_rat_le_of_le
        unfold budget
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity)
            (div_le_div_of_nonneg_right (Nat.cast_le.mpr (cap w)) (by positivity)) _) (by positivity)
    · have he : assignment (footprint (past w).run.2) w ∩ e = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        rintro v ⟨ha,hv⟩
        exact hu (by simpa only [replay_of_same replay w v ha] using hv.1)
      rw [he, measure_empty]
      exact bot_le
  let P := past
  have rp := replay
  have meas : MeasurableSet B := by
    have part : B = ⋃ h, fiber P h ∩ B := by rw [← Set.iUnion_inter, fibers_cover, Set.univ_inter]
    rw [part]
    apply MeasurableSet.iUnion
    intro h
    rcases Set.eq_empty_or_nonempty (fiber P h ∩ B) with empty|⟨u,hu,hb⟩
    · rw [empty]; exact MeasurableSet.empty
    have sub : fiber P h ⊆ B := fun _ hv => (known u _ (hv.trans hu.symm)).mpr hb
    rw [Set.inter_eq_left.mpr sub]
    exact OracleHistoryCharge.fiber_measurable rp h
  have restricted (h : Histories P) :
      law (fiber P h ∩ (B ∩ e)) ≤ law (fiber P h ∩ B) * b := by
    rcases Set.eq_empty_or_nonempty (fiber P h ∩ B) with empty|⟨u,hu,hb⟩
    · rw [← Set.inter_assoc,empty,Set.empty_inter,measure_empty]
      exact bot_le
    have sub : fiber P h ⊆ B := fun _ hv => (known u _ (hv.trans hu.symm)).mpr hb
    rw [← Set.inter_assoc,Set.inter_eq_left.mpr sub]
    exact localBound h
  calc
    law (B ∩ e) = law (⋃ h, fiber P h ∩ (B ∩ e)) := by rw [← Set.iUnion_inter, fibers_cover, Set.univ_inter]
    _ ≤ ∑' h, law (fiber P h ∩ (B ∩ e)) := measure_iUnion_le _
    _ ≤ ∑' h, law (fiber P h ∩ B) * b := ENNReal.tsum_le_tsum restricted
    _ = law B * b := by
      have disj : Pairwise (fun h j => Disjoint (fiber P h ∩ B) (fiber P j ∩ B)) :=
        fun _ _ ne => (fibers_disjoint P ne).mono Set.inter_subset_left Set.inter_subset_left
      rw [ENNReal.tsum_mul_right, ← measure_iUnion disj
        (fun h => (OracleHistoryCharge.fiber_measurable rp h).inter meas),
        ← Set.iUnion_inter, fibers_cover, Set.univ_inter]

end
end FormalProof4FHE.HasteBoots.WhirHonestWorkConditional
