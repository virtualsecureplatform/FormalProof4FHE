module
public import FormalProof4FHE.HasteBoots.WhirHonestWideGate

@[expose] public section
/-! Use the receipt floor to derive short-window bounds without any supplied stage sizes. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestReceiptWindow
open MeasureTheory
open WhirFixedAssignment (Fixed)
noncomputable section
open WhirHonestQueryRule (verifier)

open WhirHonestAdaptivePlan (value)
open InputIndexedOracle NativeTranscript
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
open NativeRootMessage (Digest)
open WhirHonestRuleRisk (violation)

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)

open WhirHonestMeasuredRelease (Reported)

open WhirHonestSelectedVerifier (incorrect)

theorem output (cap : u.base.budget ≤ 20170351071159) :
    law (violation u recipes space aux l fields) ≤ 1 / 2^81 := by
  by_cases yes : ∃ w, value (verifier u recipes space aux l fields) w ≠ none
  · obtain ⟨w,ok⟩ := yes
    have size := WhirHonestWideOutput.acceptedSizes u recipes space aux l fields w ok
    have roots := WhirHonestWideDimensions.roots l
    have requests := WhirHonestWideLookup.requests_le u
    apply WhirHonestWideDimensions.output
    intro _
    unfold WhirHonestWideDimensions.fits WhirHonestWideRelease.collection
    rw [WhirHonestShortRelease.formula]
    have le := Nat.mul_le_mul requests (show min u.base.fuel 8 + 3 ≤ 11 by omega)
    unfold WhirHonestWidePrice.limit
    omega
  · refine (measure_mono (t := ∅) ?_).trans (measure_empty.le.trans bot_le)
    exact fun w bad => (yes ⟨w,bad.2⟩).elim

/-- The supplied output is fixed across worlds. No union bound is needed. -/
theorem joint (cap : u.base.budget ≤ 16985558770015) :
    law {w | value (verifier u recipes space aux l fields) w ≠ none ∧
      (incorrect u ∨ ¬ Reported u recipes space aux l fields w)} ≤ 1 / 2^80 := by
  by_cases bad : incorrect u
  · refine (measure_mono ?_).trans ((output u recipes space aux l fields (by omega)).trans
      (ENNReal.div_le_div_left (pow_le_pow_right₀ (by norm_num) (by decide : 80 ≤ 81)) _))
    exact fun _ hit => ⟨bad,hit.1⟩
  · refine (measure_mono ?_).trans
      (WhirHonestWideReports.reports u recipes space aux l fields cap)
    exact fun _ hit => ⟨hit.1,hit.2.resolve_left bad⟩

open WhirHonestGateTable (Checked inputs)
open WhirHonestQueryInputs (fixed plans)
open WhirHonestWideGate (outer original rejected)
open WhirHonestGateVerifier (falseClaim issued)

theorem checkedJoint (s : Checked) (header : Roots → Fields s.design.c.index s.design.c.k)
    (cap : s.design.c.budget ≤ 16985558770015) :
    law {w | value (outer s aux l header) w ≠ none ∧
      (falseClaim s ∨ ¬ issued s aux l header w)} ≤ 1 / 2^80 := by
  by_cases h : s.ready = true
  · rw [original s aux l header h]
    let i := inputs s h
    refine (measure_mono ?_).trans (joint (fixed i) (plans i) (WhirHonestQueryInputs.space i)
      aux l header cap)
    rintro w ⟨hit,bad⟩
    exact ⟨hit,bad.imp (fun wrong => wrong) (fun no report => no ⟨h,report⟩)⟩
  · rw [rejected s aux l header h]
    refine (measure_mono (t := ∅) ?_).trans (measure_empty.le.trans bot_le)
    exact fun w bad => (bad.1 rfl).elim

end
end FormalProof4FHE.HasteBoots.WhirHonestReceiptWindow
