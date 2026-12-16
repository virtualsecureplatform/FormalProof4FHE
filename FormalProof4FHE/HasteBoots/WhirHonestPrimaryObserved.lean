module
public import FormalProof4FHE.HasteBoots.WhirHonestPrimaryWindow

@[expose] public section
/-! Short-window guarantees from the primary log alone, also for capacity-checked designs. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestPrimaryObserved
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirFixedAssignment (Fixed)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
open WhirHonestQueryState (collectState)
open WhirHonestQueryRule (verifier)
open WhirHonestAdaptivePlan (value cost)
open WhirHonestPrimaryRun (FitsAt)
open WhirHonestPrimarySize (work bounds)
open WhirHonestWideRelease (collection overflow late)
noncomputable section

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)

open WhirHonestSelectedVerifier (incorrect)
open WhirHonestMeasuredRelease (Reported)
open WhirHonestWidePrice (limit)
open WhirHonestPrimaryAllowance (primary accepted)

def short (b : ℕ) (w : World) :=
  value (verifier u recipes space aux l fields) w ≠ none ∧ work u recipes space aux l fields w ≤ b

theorem output :
    law {w | incorrect u ∧ short u recipes space aux l fields 20170351071163 w} ≤ 1 / 2^81 := by
  refine (measure_mono ?_).trans (WhirHonestPrimaryWindow.output u recipes space aux l fields)
  rintro w ⟨bad,yes,small⟩
  refine ⟨bad,primary u recipes space aux l fields limit w yes ?_⟩
  unfold limit
  omega

theorem joint :
    law {w | short u recipes space aux l fields 16985558770018 w ∧
      (incorrect u ∨ ¬ Reported u recipes space aux l fields w)} ≤ 1 / 2^80 := by
  refine (measure_mono ?_).trans (WhirHonestPrimaryWindow.joint u recipes space aux l fields)
  rintro w ⟨⟨yes,small⟩,bad⟩
  exact ⟨primary u recipes space aux l fields _ w yes (by omega),bad⟩

/-- Any remaining overrun needs both a long primary and a long joint replay. -/
theorem residual :
    law {w | value (verifier u recipes space aux l fields) w ≠ none ∧
      (incorrect u ∨ ¬ Reported u recipes space aux l fields w)} ≤
    1 / 2^80 + law {w | value (verifier u recipes space aux l fields) w ≠ none ∧
      16985558770018 < work u recipes space aux l fields w ∧
      ¬ FitsAt u recipes space aux l fields (2^46) w ∧
      2^46 < collection u l 8 + work u recipes space aux l fields w} := by
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans
    (add_le_add (WhirHonestPrimaryWindow.joint u recipes space aux l fields) le_rfl))
  rintro w ⟨yes,bad⟩
  by_cases hit : accepted u recipes space aux l fields (2^46) w
  · exact .inl ⟨hit,bad⟩
  right
  refine ⟨yes,lt_of_not_ge fun small => hit (primary u recipes space aux l fields _ w yes
    (by omega)),fun fit => hit (WhirHonestPrimaryAllowance.measured u recipes space aux l fields
      _ w yes fit),?_⟩
  exact lt_of_not_ge fun enough => hit ⟨yes,(Nat.add_le_add_right (min_le_right _ _) _).trans enough⟩

open WhirHonestGateTable (Checked inputs)
open WhirHonestQueryInputs (fixed plans)
open WhirHonestWideGate (outer original rejected)
open WhirHonestGateVerifier (falseClaim issued)

variable (s : Checked) (header : Roots → Fields s.design.c.index s.design.c.k)

def observed (w : World) :=
  if h : s.ready = true then
    let i := inputs s h
    work (fixed i) (plans i) (WhirHonestQueryInputs.space i) aux l header w
  else 0

theorem checkedJoint :
    law {w | value (outer s aux l header) w ≠ none ∧ observed aux l s header w ≤ 16985558770018 ∧
      (falseClaim s ∨ ¬ issued s aux l header w)} ≤ 1 / 2^80 := by
  by_cases h : s.ready = true
  · rw [original s aux l header h]
    let i := inputs s h
    refine (measure_mono ?_).trans (joint (fixed i) (plans i) (WhirHonestQueryInputs.space i)
      aux l header)
    rintro w ⟨hit,small,bad⟩
    rw [observed,dite_eq_left h] at small
    exact ⟨⟨hit,small⟩,bad.imp (fun wrong => wrong) (fun no report => no ⟨h,report⟩)⟩
  · rw [rejected s aux l header h]
    refine (measure_mono (t := ∅) ?_).trans (measure_empty.le.trans bot_le)
    exact fun w bad => (bad.1 rfl).elim

end
end FormalProof4FHE.HasteBoots.WhirHonestPrimaryObserved
