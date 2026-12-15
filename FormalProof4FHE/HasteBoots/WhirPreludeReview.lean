module
public import FormalProof4FHE.HasteBoots.WhirBranchReview

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirPreludeReview
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirLookupRegistration (Setup Prelude verify branch parent rawBefore before)
open WhirForkExecution (Check Passed)
open WhirTerminalMachine (Job)
open WhirTerminalWire (session)
open WhirGkrLink (inputs)
open WhirPreludeTrace (Good events)
open WhirPreludeCases (logs tape)
open WhirPreludeObserved (Certificate guardMode)
open WhirBranchReview (check check_iff read_iff)
noncomputable section

variable {A : Type} {br ks : Setup} {index k n m : ℕ}
    (pr : Digest) (fuel attempts : ℕ) (mode : Prelude br ks index k)
    (job : WhirAuxFork.Parent → Job br ks n m k)

/-- A failed step already prevents release. Review only completed paths. -/
def follow (w : World) (log : List Observation) (p : Check A) (f : A → Bool) :=
  match WhirBranchReview.read w log p with
  | none => true
  | some x => f x

theorem follow_iff (w : World) (log : List Observation) (p : Check A) (f : A → Bool) :
    follow w log p f = true ↔ ∀ a, Passed w log p a → f a = true := by
  simp only [follow,← read_iff]
  cases WhirBranchReview.read w log p <;> simp

def review (w : World) : Bool :=
  let log := events w (rawBefore pr fuel attempts br ks mode)
  follow w log mode.initial fun (st,l) =>
  let left := verify br pr fuel attempts (branch br st l)
  follow w log left fun x =>
  follow w log (mode.second st l x) fun r =>
  let right := verify ks pr fuel attempts (branch ks st r)
  follow w log right fun y =>
  follow w log (mode.finish st l x r y) fun o =>
  let t := job (parent br ks st l r o)
  check pr fuel attempts w (events w left) (branch br st l) x
    (session t.layout.left.data t.left) (inputs t.layout.plan.left) &&
  check pr fuel attempts w (events w right) (branch ks st r) y
    (session t.layout.right.data t.right) (inputs t.layout.plan.right)

theorem review_iff (w : World) :
    review pr fuel attempts mode job w = true ↔ Good pr fuel attempts mode job w := by
  simp only [review,follow_iff,Bool.and_eq_true]
  constructor
  · intro h
    unfold Good
    intro log st l x r y o hi hx hr hy ho
    obtain ⟨left,right⟩ := h (st,l) hi x hx r hr y hy o ho
    exact ⟨(check_iff _ _ _ (WhirPreludeTrace.own hx) _ _).mp left,
      (check_iff _ _ _ (WhirPreludeTrace.own hy) _ _).mp right⟩
  · rintro good ⟨st,l⟩ hi x hx r hr y hy o ho
    obtain ⟨left,right⟩ := good st l x r y o hi hx hr hy ho
    exact ⟨(check_iff _ _ _ (WhirPreludeTrace.own hx) _ _).mpr left,
      (check_iff _ _ _ (WhirPreludeTrace.own hy) _ _).mpr right⟩

def test (l : List Observation) := review pr fuel attempts mode job (tape l)

def checked : Prelude br ks index k :=
  { mode with gate := some fun l =>
      (match mode.gate with | none => True | some f => f l) ∧ test pr fuel attempts mode job l = true }

theorem same : checked pr fuel attempts mode job = guardMode pr fuel attempts mode job := by
  simp only [checked,guardMode,test,review_iff]
  rfl

/-- Exhaustive specification over reachable successful prelude logs. -/
def certify : Bool :=
  (logs (before pr fuel attempts br ks mode)).toList.all (test pr fuel attempts mode job)

theorem certify_iff :
    certify pr fuel attempts mode job = true ↔ Certificate pr fuel attempts mode job := by
  simp only [certify,List.all_eq_true,Finset.mem_toList,test,review_iff,Certificate]

open WhirForkPath (Public)
open WhirForkVerifier (Wire Output)
open WhirSharedMachine (history)
open WhirMachineTransfer (original)
open WhirLossMass (casesOf logOf)
open WhirPreludeObserved (loss)
open OracleProgramMachine (step)

variable [NeZero k] (q : ℕ) (pub : Public n m k)
    (tail : WhirAuxFork.Parent → Wire k → Output k → Check Unit)

/-- Count failures only on self-consistent logs of completed, accepting runs. -/
def fails (l : List Observation) : Bool :=
  let p := original pr fuel attempts mode job pub tail
  let r := history step q p (tape l)
  match r.1 with
  | .inr (some _) => decide (r.2 = l) && !test pr fuel attempts mode job l
  | _ => false

theorem fails_iff (l : List Observation) :
    fails pr fuel attempts mode job q pub tail l = true ↔
      logOf (original pr fuel attempts mode job pub tail) q (tape l) = l ∧
      tape l ∈ loss pr fuel attempts mode job q pub tail := by
  simp only [fails,logOf,loss,Set.mem_ofPred_eq]
  cases (history step q (original pr fuel attempts mode job pub tail) (tape l)).1 with
  | inl => simp
  | inr x =>
    cases x <;> simp [test,← review_iff]

def failures :=
  let p := original pr fuel attempts mode job pub tail
  (WhirPreludeCases.candidates (OracleMachine.take step q p)).filter
    (fun l => fails pr fuel attempts mode job q pub tail l = true)

theorem failures_eq :
    failures pr fuel attempts mode job q pub tail =
      casesOf (original pr fuel attempts mode job pub tail) q
        (loss pr fuel attempts mode job q pub tail) := by
  ext l
  simp only [failures,casesOf,Finset.mem_filter,fails_iff]

theorem empty_iff :
    failures pr fuel attempts mode job q pub tail = ∅ ↔
      law (loss pr fuel attempts mode job q pub tail) = 0 := by
  rw [failures_eq,WhirPreludeObserved.zero_iff]

end
end FormalProof4FHE.HasteBoots.WhirPreludeReview
