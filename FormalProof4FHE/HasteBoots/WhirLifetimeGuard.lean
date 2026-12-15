module
public import FormalProof4FHE.HasteBoots.WhirLifetimeSearch

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirLifetimeGuard
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirLogSelection (Case Trace)
open OracleMachine (Command)
open WhirAdaptiveSearch (residualTest residual_hit)
open WhirLifetimeSearch (output counted eventual exposure)
open WhirAuxFinish (cell)
open scoped Classical
noncomputable section

variable {S : Type} (step : S → Command S Case) (start : S)

def uncertified : Set World :=
  {w | ∃ q c, output step start q w = .inr c ∧ ¬ c.Certified w}

theorem failure :
    uncertified step start ⊆ eventual step start Case.residual residualTest := by
  rintro w ⟨q,c,h,bad⟩
  refine (WhirLifetimeSearch.eventual_iff _ _ _ _ _).mpr ⟨q,c,h,?_⟩
  have m : w ∈ c.missed := Classical.byContradiction fun n => bad (c.valid w n)
  simpa only [residual_hit] using (WhirSelectionBias.covered_iff c w).mp m

theorem bound :
    law (uncertified step start) ≤ ∫⁻ w, exposure step start Case.residual residualTest w ∂law :=
  (measure_mono (failure step start)).trans (WhirLifetimeSearch.weighted _ _ _ _)

/-- A cover can depend on the tape. It need not identify a stopping time. -/
def Covered (w : World) := ∀ q, ∃ c : Case,
  counted step start Case.residual residualTest q w ⊆ c.residual

theorem pointwise (w : World) (ok : Covered step start w) :
    exposure step start Case.residual residualTest w ≤ 1 / 2^80 := by
  apply iSup_le
  intro q
  obtain ⟨c,sub⟩ := ok q
  simp only [residual_hit]
  refine (Finset.sum_le_sum_of_subset sub).trans ?_
  rw [← c.mass]
  exact c.risk

theorem guarded (ok : ∀ᵐ w ∂law, Covered step start w) :
    law (uncertified step start) ≤ 1 / 2^80 := by
  refine (bound step start).trans ?_
  have h : ∀ᵐ w ∂law, exposure step start Case.residual residualTest w ≤ 1 / 2^80 :=
    ok.mono (pointwise step start)
  simpa using lintegral_mono_ae (g := fun _ => 1 / 2^80) h

/-- After completion it suffices to check the final selector trace
against all reachable alternative failure logs, including later ones. -/
theorem after_return (w : World) (q : ℕ) (c : Case) (done : output step start q w = .inr c)
    (ok : ∀ j ≥ q, ∀ r ∈ WhirAdaptiveSearch.reachable
      (WhirLifetimeSearch.prefixAt step start j) (WhirLifetimeSearch.nominate Case.residual),
      ¬Disjoint (WhirLogSelection.seen (WhirLifetimeSearch.path
        (WhirLifetimeSearch.prefixAt step start q) w)) (WhirLogSelection.seen r) →
        r ∈ c.residual) : Covered step start w := by
  intro i
  let j := max i q
  have h : q ≤ j := le_max_right _ _
  refine ⟨c,(WhirLifetimeSearch.counted_mono step start Case.residual residualTest w
    (le_max_left i q)).trans ?_⟩
  intro r hr
  obtain ⟨mem,sel | touched⟩ := Finset.mem_filter.mp hr
  · rw [WhirLifetimeSearch.value] at sel
    change r ∈ WhirLifetimeSearch.nominate Case.residual (output step start j w) at sel
    rw [WhirLifetimeSearch.persists step start h w done] at sel
    exact sel
  · apply ok j h r mem
    have same : WhirLifetimeSearch.path (WhirLifetimeSearch.prefixAt step start j) w =
        WhirLifetimeSearch.path (WhirLifetimeSearch.prefixAt step start q) w := by
      obtain ⟨u,eq⟩ := Nat.exists_eq_add_of_le h
      rw [eq]
      exact congrArg Prod.snd (OracleMachine.completed_run step q u start
        (WhirSharedMachine.shared w) c done)
    rw [← same]
    exact touched

end
end FormalProof4FHE.HasteBoots.WhirLifetimeGuard
