module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamHeaderMenu

@[expose] public section
/-! Only the entry at the first digest determines subsequent roots and the producer task. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamEntries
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

structure Schema where
  c : WhirLogSelection.Case
  claim : WhirPbsRelation.Claim
  aux : WhirOtp.Memory
  br : WhirHonestEncodedReader.Bank c.rl
  ks : WhirHonestEncodedReader.Bank c.rr

structure Entry (s : Schema) where
  seed : WhirHonestQueryInputs.Seed s.c s.br s.ks
  wire : WhirPbsHonest.Wiring s.c.m s.claim.n
  valid : WhirHonestGateInputs.check ⟨s.c,s.claim,s.aux,fun _ => wire,s.br,s.ks,fun _ => seed⟩
    (fun _ => 0) = true

def table (s : Schema) (r : Digest → Entry s) : Checked :=
  ⟨⟨s.c,s.claim,s.aux,fun d => (r d).wire,s.br,s.ks,fun d => (r d).seed⟩,
    true,fun _ d => (r d).valid⟩

def schema (x : Checked) : Schema :=
  ⟨x.design.c,x.design.claim,x.design.aux,x.design.br,x.design.ks⟩

def entry (x : Checked) (h : x.ready = true) (d : Digest) : Entry (schema x) :=
  ⟨x.design.seeds d,x.design.wires d,x.valid h d⟩

theorem recover (x : Checked) (h : x.ready = true) :
    table (schema x) (entry x h) = x := by
  cases x
  dsimp only at h
  subst_vars
  rfl

open WhirHonestRootSelector.Row (selector)
open WhirHonestFixedSampling (bl dr)
open WhirHonestFourRoots (collect)
variable (s : Schema) (r t : Digest → Entry s) (a : Advice) (l : Layout)
    (f : Roots → Fields s.c.index s.c.k) (w : World)

abbrev base := fixed (inputs (table s r) rfl)
abbrev plan := plans (inputs (table s r) rfl)
abbrev room := space (inputs (table s r) rfl)

def first := selector l s.c.ctx (WhirHonestRootSchedule.initial a.aux s.aux) 0
def later (d : Digest) := selector l s.c.ctx (WhirHonestRootSchedule.later a.aux
  (compiled (base s r)) s.aux (bl (base s r) (plan s r)) (dr (base s r) (plan s r)) d)
def initial := collect (first s a l) (later s r a l)

private abbrev Data := WhirGkrCircuit.Plan s.c.br s.c.ks s.c.n s.c.m s.c.k ×
  WhirOtp.Memory × WhirOtp.Memory

private def dataAt (d : Digest) : Data s :=
  (((compiled (base s r)).reg.template d).job.layout.plan,
    bl (base s r) (plan s r) d,dr (base s r) (plan s r) d)

private theorem dataEq (d : Digest) :
    dataAt s r d = dataAt s (fun _ => r d) d := by
  unfold dataAt
  exact Prod.ext rfl (Prod.ext rfl rfl)

private theorem single (d : Digest) :
    later s r a l d = later s (fun _ => r d) a l d := by
  unfold later WhirHonestRootSchedule.later WhirHonestTemplate.sources WhirHonestTemplate.template
  have eq := congrArg (fun p : Data s =>
    selector l s.c.ctx (WhirHonestSource.blocks a.aux.first.w
      (WhirHonestMatrix.base (WhirMultiplicity.circuit (WhirGkrCircuit.spec p.1))
        s.aux p.2.1 p.2.2) a.aux.first.half)) (dataEq s r d)
  unfold dataAt at eq
  dsimp only at eq
  exact eq

private theorem collectFirst (p : Program Digest)
    (q : Digest → WhirGroupSlots.Row → Program Digest) :
    value (collect p q) w 0 = value p w := by
  have pureValue (x : Roots) : value (.pure x) w = x := rfl
  unfold collect
  simp only [result,pureValue]
  rfl

theorem digest : value (initial s r a l) w 0 = value (first s a l) w :=
  collectFirst w _ _

theorem rootsEq (h : r (value (first s a l) w) = t (value (first s a l) w)) :
    value (initial s r a l) w = value (initial s t a l) w := by
  have e : later s r a l (value (first s a l) w) = later s t a l (value (first s a l) w) := by
    rw [single,single s t,h]
  unfold initial collect
  simp only [result,e]

abbrev Task := WhirHonestJointHistory.Job (WhirHonestEncodedReader.spec s.c.l s.br)
  (WhirHonestEncodedReader.spec s.c.z s.ks) s.c.br s.c.ks s.c.n s.c.m s.c.k s.c.index

def task (rs : Roots) : Task s := WhirHonestQueryPhases.task (base s r) (plan s r) f rs

private theorem singleTask (rs : Roots) :
    task s r f rs = task s (fun _ => r (rs 0)) f rs := by rfl

theorem taskEq (rs : Roots) (h : r (rs 0) = t (rs 0)) :
    task s r f rs = task s t f rs := by
  rw [singleTask,singleTask s t,h]

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamEntries
