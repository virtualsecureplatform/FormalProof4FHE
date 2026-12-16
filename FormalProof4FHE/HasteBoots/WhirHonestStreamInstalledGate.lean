module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamInstalledLaw

@[expose] public section
/-! Certify the assignment actually returned by the installed capacity check. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamInstalledGate
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirHonestQueryState (collectState)
open WhirFixedAssignment (Fixed)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
open WhirLifetimeSearch (path)
open WhirSharedMachine (history)
noncomputable section

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)

open WhirHonestStreamSemantic (certified)
open WhirHonestStreamInstalledJoint (Reported)
open WhirHonestStreamInstalledLaw (bad joint)
open WhirHonestAdaptivePlan (value)
open WhirFixedAssignment (compiled)
open WhirHonestSelectedVerifier (check audit)
open WhirHonestWindowCalls (pick)
open WhirHonestGateTable (Checked inputs)
open WhirHonestQueryInputs (fixed plans)
open WhirHonestWideSelection (installed)
open WhirHonestGateVerifier (falseClaim)

private theorem accepted (p : OracleProgram.Program Fixed) (w : World) (f : Fixed)
    (eq : value (audit p) w = some f) :
    f = value p w ∧ value (WhirStatement.verifier (compiled (value p w))) w ≠ none := by
  rw [audit,WhirHonestAdaptivePlan.result] at eq
  unfold check value at eq
  rw [WhirLookupRegistration.monitored] at eq
  unfold value
  dsimp only at eq
  cases h : (OracleProgram.run (WhirStatement.verifier (compiled
    (OracleProgram.run p (WhirSharedMachine.shared w)).run.1)) (WhirSharedMachine.shared w)).run.1 <;>
    simp [h] at eq ⊢
  exact eq.symm

def loss : Set World := {w | ∃ f,
  value (audit (pick u recipes space aux l fields)) w = some f ∧
    (u.claim.output ≠ WhirPbsRelation.result u.claim ∨
      ¬ (Reported u recipes space aux l fields w ∧ certified (compiled f) w))}

theorem direct : law (loss u recipes space aux l fields) ≤ 1 / 2^78 := by
  refine (measure_mono ?_).trans (joint u recipes space aux l fields)
  rintro w ⟨f,hit,no⟩
  obtain ⟨eq,ok⟩ := accepted _ w f hit
  rw [eq,WhirHonestStreamInstalledTruth.pick] at no
  rw [WhirHonestStreamInstalledTruth.pick] at ok
  refine ⟨ok,?_⟩
  rintro ⟨⟨yes,report⟩,valid⟩
  exact no.elim (fun ne => ne yes) (fun fail => fail ⟨report,valid⟩)

variable (s : Checked) (header : Roots → Fields s.design.c.index s.design.c.k)

def issued (w : World) := ∃ h : s.ready = true, let i := inputs s h
  Reported (fixed i) (plans i) (WhirHonestQueryInputs.space i) aux l header w

theorem checked :
    law {w | ∃ f, value (installed s aux l header) w = some f ∧
      (falseClaim s ∨ ¬ (issued aux l s header w ∧ certified (compiled f) w))} ≤ 1 / 2^78 := by
  unfold installed WhirHonestGateVerifier.guard
  split
  · rename_i h
    let i := inputs s h
    refine (measure_mono ?_).trans (direct (fixed i) (plans i)
      (WhirHonestQueryInputs.space i) aux l header)
    rintro w ⟨f,hit,no⟩
    refine ⟨f,hit,?_⟩
    rcases no with ne|fail
    · exact .inl ne
    · exact .inr (fun good => fail ⟨⟨h,good.1⟩,good.2⟩)
  · refine (measure_mono (t := ∅) ?_).trans (measure_empty.le.trans bot_le)
    rintro w ⟨f,hit,_⟩
    exact False.elim ((Option.some_ne_none f) (show (none : Option Fixed) = some f from hit).symm)

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamInstalledGate
