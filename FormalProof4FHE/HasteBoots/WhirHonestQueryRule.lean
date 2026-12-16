module
public import FormalProof4FHE.HasteBoots.WhirHonestQueryState
public import FormalProof4FHE.HasteBoots.WhirHonestQueryRisk

@[expose] public section
/-! Verify using the original machines, table inputs and limits.
Only the stage specifications, proof packets and registry vary with state. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestQueryRule
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open OracleProgram (Program)
open WhirFixedAssignment (Fixed compiled)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
open WhirHonestPhaseReplay (exec continueWith)
open WhirHonestQuerySchedule (Job)
open WhirHonestQueryPhases (read)
open WhirHonestQueryState (State collectState finish preflight static_guard exact_state)
open WhirHonestQuerySelector (program)
open WhirHonestSelectedVerifier (check audit)
open WhirLookupRegistration (monitor monitored)
open WhirHonestDrawRoots (Pair)
open WhirGroupSlots (Row)
noncomputable section

def erase {A : Type} (out : Option A) : Option Unit := out.map (fun _ => ())

variable (u : Fixed)

def raw (z : Job u × World) (rs : Row → Pair) :=
  let c := compiled (finish u z rs)
  let _ := c.nz
  WhirInputAudit.verifier c.l c.z u.base.pow18 u.base.d u.base.budget
    u.base.fuel u.base.attempts c.mode c.reg u.base.ctx u.base.left u.base.right
    u.base.x u.base.y u.base.lc u.base.rc

def verify (z : Job u × World) (rs : Row → Pair) : Program (Option Unit) :=
  monitor (raw u z rs) fun _ o => erase o

private theorem projected {A B : Type} (p : Program (Option A)) (b : B) (w : World) :
    exec (monitor p fun _ o => erase o) w =
      let r := exec (monitor p fun _ o => o.map (fun _ => b)) w
      (erase r.1,r.2) := by
  unfold exec
  rw [monitored,monitored]
  dsimp only
  cases (OracleProgram.run p (WhirSharedMachine.shared w)).run.1 <;> rfl

theorem verified (z : Job u × World) (rs : Row → Pair)
    (ok : preflight u.base = true) (w : World) :
    exec (verify u z rs) w =
      let r := exec (check (finish u z rs)) w
      (erase r.1,r.2) := by
  have pass := (static_guard u z rs).trans ok
  unfold preflight at pass
  unfold check WhirStatement.verifier
  rw [ite_eq_left pass]
  exact projected (raw u z rs) (finish u z rs) w

variable (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)

def verifier : Program (Option Unit) :=
  if preflight u.base then
    OracleProgram.bind (collectState u recipes space aux l fields) fun t =>
      verify u (read u recipes space fields t.1) t.2
  else .pure none

theorem checked (w : World) (ok : preflight u.base = true) :
    exec (verifier u recipes space aux l fields) w =
      let r := exec (audit (program aux l u recipes space fields)) w
      (erase r.1,r.2) := by
  rw [verifier,ite_eq_left ok]
  unfold audit
  exact continueWith (exact_state u recipes space aux l fields)
    (f := check) (g := fun t => verify u (read u recipes space fields t.1) t.2)
    erase (fun t => verified u (read u recipes space fields t.1) t.2 ok) w

end
end FormalProof4FHE.HasteBoots.WhirHonestQueryRule
