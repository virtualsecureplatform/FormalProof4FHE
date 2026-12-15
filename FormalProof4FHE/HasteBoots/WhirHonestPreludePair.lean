module
public import FormalProof4FHE.HasteBoots.WhirHonestLookupReady

@[expose] public section
/-! Derive the guarded prelude result in one world from two successful
branch executions and the surrounding transcript steps. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestPreludePair
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirLookupRegistration (Setup Prelude Start Packet Finish branch parent before rawBefore
  Allowed monitored)
open WhirDeltaExecution (Built)
open WhirHonestLookupReady (Ready)
open WhirPreludeAudit (Returns unique)
open WhirPreludeTrace (Good)
open WhirPreludeObserved (guardMode)
open WhirTerminalMachine (Job)
noncomputable section

variable {s t : Setup} {n m k i : ℕ} (pr : Digest) (fuel attempts : ℕ)
    (mode : Prelude s t i k) (w : World)

structure Path (mode : Prelude s t i k) (w : World) where
  start : Start i
  left : Packet s
  x : Built
  right : Packet t
  y : Built
  last : Finish k
  initial : Returns w mode.initial (start,left)
  second : Returns w (mode.second start left x) right
  finish : Returns w (mode.finish start left x right y) last

variable (path : Path mode w)

def par := parent s t path.start path.left path.right path.last

structure Both (job : Job s t n m k) : Prop where
  br : Ready pr fuel attempts w (branch s path.start path.left) path.x
    job.layout.plan.left job.layout.left.data job.left
  ks : Ready pr fuel attempts w (branch t path.start path.right) path.y
    job.layout.plan.right job.layout.right.data job.right

variable (job : WhirAuxFork.Parent → Job s t n m k)

theorem good (ok : Both pr fuel attempts mode w path (job (par mode w path))) :
    Good pr fuel attempts mode job w := by
  intro st l x r y o hi hx hr hy ho
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (unique (p := mode.initial) (w := w) hi.1 path.initial)
  obtain rfl := unique ok.br.accepted (show Returns w _ x from hx.1)
  obtain rfl := unique path.second (show Returns w _ r from hr.1)
  obtain rfl := unique ok.ks.accepted (show Returns w _ y from hy.1)
  obtain rfl := unique path.finish (show Returns w _ o from ho.1)
  exact ⟨ok.br.logged,ok.ks.logged⟩

theorem raw (ok : Both pr fuel attempts mode w path (job (par mode w path))) :
    Returns w (rawBefore pr fuel attempts s t mode) (par mode w path,path.last.body) := by
  unfold rawBefore
  refine WhirPreludeAudit.bind.mpr ⟨_,path.initial,?_⟩
  refine WhirPreludeAudit.bind.mpr ⟨_,ok.br.accepted,?_⟩
  refine WhirPreludeAudit.bind.mpr ⟨_,path.second,?_⟩
  refine WhirPreludeAudit.bind.mpr ⟨_,ok.ks.accepted,?_⟩
  exact WhirPreludeAudit.bind.mpr ⟨_,path.finish,WhirPreludeAudit.pure.mpr rfl⟩

theorem checked (ok : Both pr fuel attempts mode w path (job (par mode w path)))
    (allow : Allowed pr fuel attempts s t mode w) :
    Returns w (before pr fuel attempts s t (guardMode pr fuel attempts mode job))
      (par mode w path,path.last.body) := by
  have same := WhirPreludeObserved.execution pr fuel attempts mode job w
  simp only [good pr fuel attempts mode w path job ok,ite_true,Prod.mk.eta] at same
  rw [Returns,same]
  have hit := raw pr fuel attempts mode w path job ok
  unfold Allowed at allow
  unfold before
  cases eq : mode.gate with
  | none => exact hit
  | some test =>
    rw [eq] at allow
    rw [monitored]
    dsimp only at allow ⊢
    rw [ite_eq_left allow]
    exact hit

end
end FormalProof4FHE.HasteBoots.WhirHonestPreludePair
