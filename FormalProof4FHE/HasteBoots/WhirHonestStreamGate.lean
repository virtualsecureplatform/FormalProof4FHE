module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamMeasured

@[expose] public section
/-! Lift the packed replay guarantee through the capacity check on the original outer verifier. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamGate
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirHonestGateTable (Checked inputs)
open WhirHonestGateVerifier (falseClaim)
open WhirHonestQueryInputs (fixed plans space)
open WhirHonestAdaptivePlan (value)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirHonestWideGate (outer original rejected)
open WhirHonestOuterClaims (certified)
open WhirHonestPrimaryObserved (observed)
open WhirOodBinding (Auxiliary)
noncomputable section

variable (s : Checked) {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (fields : Roots → Fields s.design.c.index s.design.c.k)

def issued (w : World) :=
  ∃ h : s.ready = true, let i := inputs s h
    certified (fixed i) (plans i) (space i) aux l fields w

def bad : Set World :=
  {w | value (outer s aux l fields) w ≠ none ∧ (falseClaim s ∨ ¬ issued s aux l fields w)}

private theorem pass (h : s.ready = true) :
    let i := inputs s h
    bad s aux l fields ⊆ WhirHonestStreamClaims.bad (fixed i) (plans i) (space i) aux l fields := by
  intro i w hit
  obtain ⟨ok,wrong⟩ := hit
  rw [original s aux l fields h] at ok
  rcases wrong with ne|no
  · exact WhirHonestStreamClaims.included (fixed i) (plans i) (space i) aux l fields ⟨ne,ok⟩
  · exact ⟨ok,fun good => no ⟨h,good⟩⟩

private theorem empty (h : s.ready ≠ true) : bad s aux l fields = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro w ⟨ok,_⟩
  rw [rejected s aux l fields h] at ok
  exact ok rfl

theorem joint : law (bad s aux l fields) ≤ 1 / 2^81 := by
  by_cases h : s.ready = true
  · let i := inputs s h
    exact (measure_mono (pass s aux l fields h)).trans
      (WhirHonestStreamClaims.registered (fixed i) (plans i) (space i) aux l fields)
  · rw [empty s aux l fields h,measure_empty]
    exact bot_le

theorem output :
    law {w | falseClaim s ∧ value (outer s aux l fields) w ≠ none} ≤ 1 / 2^81 :=
  by
    refine (measure_mono ?_).trans (joint s aux l fields)
    rintro w ⟨ne,ok⟩
    exact ⟨ok,.inl ne⟩

theorem window :
    law {w | w ∈ bad s aux l fields ∧
      (s.design.c.budget * s.design.c.n ≤ 2^135 ∨ observed aux l s fields w ≤ 53176380189155)} ≤
      1 / 2^81 := by
  by_cases h : s.ready = true
  · let i := inputs s h
    by_cases small : s.design.c.budget * s.design.c.n ≤ 2^135
    · refine (measure_mono ?_).trans
        (WhirHonestStreamClaims.smaller (fixed i) (plans i) (space i) aux l fields small)
      exact fun _ hit => pass s aux l fields h hit.1
    · refine (measure_mono ?_).trans (WhirHonestStreamMeasured.short
        (fixed i) (plans i) (space i) aux l fields)
      rintro w ⟨hit,sz⟩
      rw [observed,dite_eq_left h] at sz
      exact ⟨pass s aux l fields h hit,sz.resolve_left small⟩
  · rw [empty s aux l fields h]
    simp

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamGate
