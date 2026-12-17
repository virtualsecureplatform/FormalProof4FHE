module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeParents
public import FormalProof4FHE.HasteBoots.WhirHonestNativeRecovery

@[expose] public section
/-! Reduce the full installed-header obligation to the output of one
checked attempt, at the four roots returned by the initial schedule. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeCaptured
open InputIndexedOracle NativeTranscript
open WhirHonestNativeParents (Covers installed)
open WhirHonestPackageRun (InputPlan)
open WhirHonestPackageSampler (left right)
open WhirHonestChainWriter (write)
open WhirHonestGuardedProducer (checked)
open WhirHonestCommitPlan (context Fields)
open WhirHonestCompleteAnchor (Includes)
open WhirHonestCompleteWritten (Headers)
open WhirHonestCompleteIssue (Static job assignment recipe)
open WhirHonestCompleteCollect (base sampled)
open WhirHonestCompiledWriter (commitments)
open WhirHonestQueryInputs (fixed plans sources)
open WhirHonestNativeRecord (start)
open WhirHonestAdaptivePlan (value)
open WhirHonestStreamDesign (Request)
open WhirHonestLoop (Run)
open WhirLookupRegistration (Branch)
open WhirHonestFourRoots (Roots)
open WhirFixedAssignment (Fixed)
noncomputable section

def Captured (u : Fixed) (x : InputPlan u) (h : Fields u.base.index u.base.k) (rs : Roots)
    (w : World) :=
  ∀ bl dr i j obs, Run w (checked u.base.d u.base.fuel 1 u.aux x h rs
      x.base.job.layout.plan.left x.base.job.layout.plan.right) ((bl,i),(dr,j)) obs →
    ∀ (b : Branch u.base.br) (d : Branch u.base.ks),
    b.parent = context h rs h.br (rs 1) →
    d.parent = context h rs h.ks (rs 2) →
    Includes u.base.d u.base.fuel u.base.attempts w b
      (write bl u.aux (left x) x.flags.left) x.br.head ∧
    Includes u.base.d u.base.fuel u.base.attempts w d
      (write dr u.aux (right x) x.flags.right) x.ks.head

open WhirHonestQuerySchedule (Job)
open WhirHonestQuerySampling (Sampled)
open WhirHonestCompleteInstalled (target selected)
open WhirHonestQueryPhases (initial)
open WhirHonestRecipeSelection (FirstOnly)

section
variable {S R : Type} {q g : ℕ} (aux : WhirOodBinding.Auxiliary S R q g)
    (layout : WhirHonestLayout.Layout) (u : Fixed) (w : World) (j : Job u)
    (ys : NativeRootMessage.Digest → InputPlan u)
    (fs : Roots → Fields u.base.index u.base.k)
local notation "V" => value (initial u ys aux layout) w

def AtJob := ∀ i k, Headers (target aux layout u w j) (selected u w j) w aux layout j.h i k

private theorem val {A : Type} (p : OracleProgram.Program A) (a : A)
    (h : (OracleProgram.run p (WhirSharedMachine.shared w)).run.1 = a) :
    value p w = a := h

theorem roots (pre : FirstOnly layout) (hit : Sampled u ys aux layout fs w j) :
    commitments u j.seed w aux layout = V := by
  have h := (WhirHonestRootSchedule.exact_run aux layout
    (WhirFixedAssignment.compiled u) u.aux (WhirHonestFixedSampling.bl u ys)
    (WhirHonestFixedSampling.dr u ys) w pre).1
  rw [hit.seed,hit.digest]
  exact (val w (initial u ys aux layout) _ h).symm

theorem cover (pre : FirstOnly layout) (hit : Sampled u ys aux layout fs w j)
    (cap : Captured u (ys j.key) (fs V) V w) : Covers aux layout u w j := by
  have eq := roots aux layout u w j ys fs pre hit
  rw [← eq,← hit.header,← hit.seed] at cap
  obtain ⟨i,k,obs,run⟩ := hit.produced
  exact cap j.b j.d i k obs (run 1 (by decide))
end

variable (r : Request) (ok : r.table.ready = true) (w : World)
local notation "I" => base r ok
local notation "U" => fixed I
local notation "J" => job r ok w
local notation "V" => value (start r ok) w

def Written := AtJob r.advice.aux r.layout U w J

theorem transport (pre : Static r ok) (hit : sampled r ok w)
    (cap : Captured U (plans I (J).key) (r.fields V) V w) : Written r ok w := by
  have built := WhirHonestCompleteInstalled.valid r.advice.aux r.layout U w (plans I) J
    pre.attempts pre.route (sources I) pre.stable pre.result pre.first pre.sep r.fields hit
  exact installed r.advice.aux r.layout U w J pre.sep built
    (cover r.advice.aux r.layout U w J (plans I) r.fields pre.first hit cap)

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeCaptured
