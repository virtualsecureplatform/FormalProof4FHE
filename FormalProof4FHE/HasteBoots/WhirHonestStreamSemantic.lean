module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamReport

@[expose] public section
/-! Joint statement soundness for the transcript-selected verifier on the original oracle. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamSemantic
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirFixedAssignment (Fixed)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
noncomputable section

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)

open WhirHonestQueryRule (verifier)
open WhirHonestAdaptivePlan (value)
open WhirHonestWideJoint (Reported)
open WhirHonestStreamTruth (witnessed)
open WhirFixedAssignment (compiled)

open WhirHonestStreamReport (original same)
open WhirHonestStreamTruth (valid)
open WhirHonestSelectedVerifier (audit check)
open WhirHonestQuerySelector (program)
open WhirHonestQueryRule (erase)
open WhirLogSelection (Case)

def certified (c : Case) (w : World) :=
  ∃ a p o, value (WhirStatement.verifier c) w = some (a,p,o) ∧ valid c a o

def bad : Set World :=
  {w | value (verifier u recipes space aux l fields) w ≠ none ∧
    ¬ (Reported u recipes space aux l fields w ∧
      certified (compiled (value (program aux l u recipes space fields) w)) w)}

private theorem monitor (pick : OracleProgram.Program Fixed) (w : World) :
    erase (value (audit pick) w) ≠ none ↔
      value (WhirStatement.verifier (compiled (value pick w))) w ≠ none := by
  rw [audit,WhirHonestAdaptivePlan.result]
  unfold check value erase
  rw [WhirLookupRegistration.monitored]
  simp

theorem accepts (w : World) :
    value (verifier u recipes space aux l fields) w ≠ none ↔
      value (WhirStatement.verifier (compiled (value (program aux l u recipes space fields) w))) w ≠ none := by
  rw [WhirHonestRuleRisk.decision,monitor]

private theorem recover (c : Case) (w : World)
    (h : witnessed c w) (ok : value (WhirStatement.verifier c) w ≠ none) : certified c w := by
  obtain ⟨⟨a,p,o⟩,hit⟩ := Option.ne_none_iff_exists'.mp ok
  exact ⟨a,p,o,hit,WhirHonestStreamTruth.checked c w a p o h hit⟩

theorem joint : law (bad u recipes space aux l fields) ≤ 1 / 2^78 := by
  refine (measure_mono ?_).trans (WhirHonestWideJoint.reports u recipes space aux l fields)
  rintro w ⟨ok,no⟩
  refine ⟨ok,fun rep => no ⟨rep,?_⟩⟩
  refine recover _ w ?_ ((accepts u recipes space aux l fields w).mp ok)
  rw [same u recipes space aux l fields w]
  exact original u recipes space aux l fields w ok rep

theorem returned (c : Case) (w : World) (h : certified c w)
    (a : WhirAuxFork.Parent) (p : WhirForkVerifier.Wire c.k) (o : WhirForkVerifier.Output c.k)
    (hit : value (WhirStatement.verifier c) w = some (a,p,o)) :
    valid c a o := by
  obtain ⟨b,r,t,ok,good⟩ := h
  cases Option.some.inj (ok.symm.trans hit)
  exact good

private theorem failure (c : Case) (w : World) (loss : w ∈ WhirStatement.violation c) :
    value (WhirStatement.verifier c) w ≠ none ∧ ¬ certified c w := by
  obtain ⟨a,p,o,hit,no⟩ := loss
  have ok : value (WhirStatement.verifier c) w = some (a,p,o) := hit
  exact ⟨fun eq => (Option.some_ne_none _) (ok.symm.trans eq),
    fun h => no (returned c w h a p o ok).1⟩

private theorem compare (f : World → Case) (hit rep : World → Prop)
    (agree : ∀ w, hit w ↔ value (WhirStatement.verifier (f w)) w ≠ none) :
    {w | w ∈ WhirStatement.violation (f w)} ⊆ {w | hit w ∧ ¬ (rep w ∧ certified (f w) w)} := by
  intro w loss
  obtain ⟨yes,no⟩ := failure (f w) w loss
  exact ⟨(agree w).mpr yes,fun all => no all.2⟩

private theorem sub (f : World → Case) :
    {w | w ∈ WhirPbsRelation.inconsistent (f w)} ⊆ {w | w ∈ WhirStatement.violation (f w)} := by
  intro w loss
  exact WhirPbsRelation.subset (f w) loss

theorem statement :
    law {w | w ∈ WhirStatement.violation
      (compiled (value (program aux l u recipes space fields) w))} ≤ 1 / 2^78 := by
  refine (measure_mono ?_).trans (joint u recipes space aux l fields)
  exact compare (fun w => compiled (value (program aux l u recipes space fields) w))
    (fun w => value (verifier u recipes space aux l fields) w ≠ none)
    (Reported u recipes space aux l fields) (accepts u recipes space aux l fields)

theorem inconsistent :
    law {w | w ∈ WhirPbsRelation.inconsistent
      (compiled (value (program aux l u recipes space fields) w))} ≤ 1 / 2^78 := by
  refine (measure_mono ?_).trans (statement u recipes space aux l fields)
  exact sub (fun w => compiled (value (program aux l u recipes space fields) w))

open WhirHonestGateTable (Checked inputs)
open WhirHonestQueryInputs (fixed plans)
open WhirHonestWideGate (outer)

variable (s : Checked) (header : Roots → Fields s.design.c.index s.design.c.k)

def issued (w : World) := ∃ h : s.ready = true, let i := inputs s h
  Reported (fixed i) (plans i) (WhirHonestQueryInputs.space i) aux l header w ∧
  certified (compiled (value (program aux l (fixed i) (plans i)
    (WhirHonestQueryInputs.space i) header) w)) w

theorem checked :
    law {w | value (outer s aux l header) w ≠ none ∧
      (WhirHonestGateVerifier.falseClaim s ∨ ¬ issued aux l s header w)} ≤ 1 / 2^78 := by
  refine (measure_mono ?_).trans (WhirHonestWideJoint.checkedJoint aux l s header)
  rintro w ⟨hit,wrong⟩
  refine ⟨hit,wrong.imp_right ?_⟩
  rintro no ⟨h,rep⟩
  let i := inputs s h
  rw [WhirHonestWideGate.original s aux l header h] at hit
  apply no
  refine ⟨h,rep,?_⟩
  have ok := (accepts (fixed i) (plans i) (WhirHonestQueryInputs.space i) aux l header w).mp hit
  refine recover _ w ?_ ok
  have eq := same (fixed i) (plans i) (WhirHonestQueryInputs.space i) aux l header w
  exact eq.symm ▸ original (fixed i) (plans i) (WhirHonestQueryInputs.space i) aux l header w hit rep

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamSemantic
