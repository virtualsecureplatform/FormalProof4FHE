module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamSnapshot

@[expose] public section
/-! Replay either collector from the selected snapshot on the original oracle. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamEntryReplay
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open OracleProgram (Program)
open WhirHonestAdaptivePlan (value result)
open WhirHonestStreamDesign (Request audit)
open WhirHonestGateTable (Checked inputs)
open WhirHonestQueryInputs (fixed plans space)
open WhirHonestFourRoots (Roots)
open WhirHonestCommitPlan (Fields)
open WhirHonestLayout (Layout)
open WhirHonestStreamAdvice (Advice)
open WhirFixedAssignment (Fixed compiled)
open WhirHonestPackageRun (InputPlan)
noncomputable section

open WhirHonestStreamEntries
open WhirHonestStreamSnapshot
open WhirHonestQuerySchedule (chosen)
open WhirHonestRegistryPlacement (Within)
open WhirHonestWideSelection (installed selector)
variable (a : Advice) (l : Layout) (w : World)

def installFrom (b : Snapshot) : Fixed :=
  let t := WhirHonestReaderTape.recorded b.u b.x w
  let u := WhirHonestReaderFixed.fixed t b.u
  let y := WhirHonestReaderFixed.recipe t b.u b.x
  let pkg := WhirHonestStageRegistry.entry u.base.d u.base.fuel u.aux w y
  let ok := b.fits (WhirHonestRegistryReplay.key a.aux l u w)
  WhirHonestCompiledWriter.install
    (WhirHonestRegistryReplay.updated a.aux l u w pkg ⟨ok.row,ok.gate⟩) y w a.aux l b.header

def selectFrom (b : Snapshot) : Fixed :=
  let log := (OracleProgram.run (WhirHonestPackageRun.sample b.u b.x)
    (WhirSharedMachine.shared w)).run.2
  let packet := WhirHonestQueryTape.family b.u b.x b.header b.key (WhirPreludeCases.tape log)
  value (WhirHonestQuerySelector.resume a.aux l b.u packet) w

section
variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    (fields : Roots → Fields u.base.index u.base.k)

private theorem installJob (j : WhirHonestQuerySchedule.Job u) :
    WhirHonestQuerySelector.installed a.aux l u w j = installFrom a l w (snap u j) := by rfl

private theorem selectJob (j : WhirHonestQuerySchedule.Job u) :
    value (WhirHonestQuerySelector.nextStep a.aux l u
      (j,WhirPreludeCases.tape (OracleProgram.run (WhirHonestQuerySchedule.stage u j)
        (WhirSharedMachine.shared w)).run.2)) w = selectFrom a l w (snap u j) := by rfl

private theorem pureValue {A : Type} (x : A) : value (.pure x) w = x := rfl

theorem install_eq :
    value (WhirHonestWindowCalls.pick u recipes space a.aux l fields) w =
      installFrom a l w (snap u (chosen u recipes space a.aux l fields w)) := by
  rw [WhirHonestWindowCalls.pick,result,pureValue,← installJob]
  exact WhirHonestInstalledState.exactState u recipes space a.aux l fields w

private theorem observed (j : WhirHonestQuerySchedule.Job u) :
    value (WhirPreludeReplay.observe (WhirHonestQuerySchedule.stage u j)
      (fun log => (j,WhirPreludeCases.tape log))) w =
    (j,WhirPreludeCases.tape (OracleProgram.run (WhirHonestQuerySchedule.stage u j)
        (WhirSharedMachine.shared w)).run.2) := by
  unfold value
  rw [WhirPreludeReplay.observed]

theorem select_eq :
    value (WhirHonestQuerySelector.program a.aux l u recipes space fields) w =
      selectFrom a l w (snap u (chosen u recipes space a.aux l fields w)) := by
  rw [WhirHonestQuerySelector.program,result,WhirHonestQuerySchedule.program,result,result]
  rw [observed,selectJob]
  rfl
end

def request (s : Schema) (r : Digest → Entry s) (a : Advice) (l : Layout)
    (f : Roots → Fields s.c.index s.c.k) (i : Bool) : Request :=
  ⟨table s r,a,l,f,i⟩

theorem localize (s : Schema) (r t : Digest → Entry s)
    (f : Roots → Fields s.c.index s.c.k) (i : Bool)
    (h : r (value (first s a l) w) = t (value (first s a l) w)) :
    value (audit (request s r a l f i)) w = value (audit (request s t a l f i)) w := by
  have eq : snap (base s r) (chosen (base s r) (plan s r) (room s r) a.aux l f w) =
      snap (base s t) (chosen (base s t) (plan s t) (room s t) a.aux l f w) := by
    rw [chosen_eq,chosen_eq,same s r t a l f w h]
  unfold audit request installed selector WhirHonestGateVerifier.guard
  dsimp only
  simp only [dite_eq_left (show (table s r).ready = true from rfl),
    dite_eq_left (show (table s t).ready = true from rfl)]
  have checkEq (p q : Program Fixed) (e : value p w = value q w) :
      value (WhirHonestSelectedVerifier.audit p) w =
        value (WhirHonestSelectedVerifier.audit q) w := by
    rw [WhirHonestSelectedVerifier.audit,result,WhirHonestSelectedVerifier.audit,result,e]
  split
  · exact checkEq _ _ ((install_eq a l w (base s r) (plan s r) (room s r) f).trans
      ((congrArg (installFrom a l w) eq).trans
        (install_eq a l w (base s t) (plan s t) (room s t) f).symm))
  · exact checkEq _ _ ((select_eq a l w (base s r) (plan s r) (room s r) f).trans
      ((congrArg (selectFrom a l w) eq).trans
        (select_eq a l w (base s t) (plan s t) (room s t) f).symm))

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamEntryReplay
