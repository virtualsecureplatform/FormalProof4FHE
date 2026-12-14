module
public import FormalProof4FHE.HasteBoots.WhirCheckedMachine
public import FormalProof4FHE.HasteBoots.WhirPreludeReplay

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirLocalMachine
open InputIndexedOracle NativeTranscript OracleProgram
open NativeRootMessage (Digest)
open WhirLookupRegistration (Setup Prelude branch parent verify before rawBefore Allowed monitor monitored)
open WhirForkExecution (Passed Check)
open WhirTerminalMachine (Job Link)
open WhirSharedMachine (shared)
open WhirPreludeAudit (Returns original guarded reflects)
open WhirLiftTerminal (jobs)
open WhirLiftFreeze (Source)
open WhirCheckedMachine (Guarantee)
open scoped Classical
noncomputable section

variable {br ks : Setup} {n m k index : ℕ} (pr : Digest) (fuel attempts : ℕ)
    (mode : Prelude br ks index k) (job : WhirAuxFork.Parent → Job br ks n m k)

/-- Keep any existing release condition. The additional test evaluates
only on the transcript already collected by the prelude. -/
def safe (l : List Observation) :=
  (run (guarded pr fuel attempts mode job) (shared (WhirPreludeCases.tape l))).run.1.isSome = true

def enforce : Prelude br ks index k :=
  { mode with gate := some fun l =>
      (match mode.gate with | none => True | some f => f l) ∧ safe pr fuel attempts mode job l }

theorem condition (w : World) :
    Allowed pr fuel attempts br ks (enforce pr fuel attempts mode job) w ↔
      Allowed pr fuel attempts br ks mode w ∧
      (run (guarded pr fuel attempts mode job) (shared w)).run.1.isSome = true := by
  have eq := congrArg Prod.fst (WhirPreludeReplay.local_result pr fuel attempts mode job w)
  rw [WhirPreludeReplay.localCheck,WhirPreludeReplay.observed] at eq
  change _ ↔ _ ∧ (run (guarded pr fuel attempts mode job) (shared w)).run.1.isSome = true
  change (run (guarded pr fuel attempts mode job)
    (shared (WhirPreludeCases.tape (run (original pr fuel attempts mode) (shared w)).run.2))).run.1 =
      (run (guarded pr fuel attempts mode job) (shared w)).run.1 at eq
  rw [← eq]
  rfl

theorem linked : Link pr fuel attempts (enforce pr fuel attempts mode job) job := by
  intro w allow log st l x r y o hi hx hr hy ho
  obtain ⟨a,h⟩ := Option.isSome_iff_exists.mp ((condition pr fuel attempts mode job w).mp allow).2
  have result := WhirPreludeAudit.finish_on pr fuel attempts mode job hi hx hr hy ho h
  obtain ⟨_,left,right⟩ := (WhirPreludeAudit.finish pr fuel attempts mode job).mp result
  exact ⟨WhirPreludeAudit.aligned _ _ _ _ _ _ _ left,WhirPreludeAudit.aligned _ _ _ _ _ _ _ right⟩

theorem execution (w : World) :
    (run (before pr fuel attempts br ks (enforce pr fuel attempts mode job)) (shared w)).run =
      let r := (run (before pr fuel attempts br ks mode) (shared w)).run
      (if (run (guarded pr fuel attempts mode job) (shared w)).run.1.isSome then r.1 else none,r.2) := by
  have result (p : Prelude br ks index k) :
      (run (before pr fuel attempts br ks p) (shared w)).run =
        let r := (run (rawBefore pr fuel attempts br ks p) (shared w)).run
        (if Allowed pr fuel attempts br ks p w then r.1 else none,r.2) := by
    unfold before Allowed
    cases p.gate <;> simp [monitored]
  rw [result,result,show rawBefore pr fuel attempts br ks (enforce pr fuel attempts mode job) =
    rawBefore pr fuel attempts br ks mode from rfl]
  by_cases allow : Allowed pr fuel attempts br ks mode w <;>
    by_cases guard : (run (guarded pr fuel attempts mode job) (shared w)).run.1.isSome = true <;>
    simp [condition,allow,guard]

theorem same_calls (w : World) :
    (run (before pr fuel attempts br ks (enforce pr fuel attempts mode job)) (shared w)).run.2 =
    (run (before pr fuel attempts br ks mode) (shared w)).run.2 :=
  by rw [execution]

variable {gl gr rl rr h t b f : ℕ} (pow18 : Bool) [NeZero k] (q : ℕ)
    (stages : WhirAuxFork.Parent → WhirLiftTerminal.Stage br ks n m k) (ctx : Digest)
    (left : Source br gl rl h t b f) (right : Source ks gr rr h t b f)

/-- The machine performs the alignment test locally. Its prelude has
exactly the original calls, and no link certificate is assumed. -/
theorem machine (hq : q ≤ 2^128) :
    Guarantee pow18 pr q fuel attempts
      (enforce pr fuel attempts mode (jobs stages)) stages ctx left right :=
  WhirCheckedMachine.linked pow18 pr q fuel attempts _ stages ctx left right
    (linked pr fuel attempts mode (jobs stages)) hq

end
end FormalProof4FHE.HasteBoots.WhirLocalMachine
