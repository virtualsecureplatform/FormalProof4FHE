module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamSplitReplay

@[expose] public section
/-! Simulate arbitrary reserved requests from a reference tape and retain only the other commands. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamSplitProgram
open InputIndexedOracle NativeTranscript MeasureTheory
open OracleProgram (Program run)
open WhirHonestAdaptivePlan (value cost result)
open WhirGroundQueries (answer)
open WhirLifetimeSearch (path member on_path)
open WhirLogSelection (Trace seen record chosen fixed)
open WhirAuxFinish (cell)
open WhirPreludeCases (logs tape)
open WhirHonestStreamDomain (name)
open WhirSharedMachine (shared)
open scoped Classical
noncomputable section

open WhirHonestStreamSplitMass (mix)
open WhirHonestStreamCache (key)
open WhirHonestStreamEightyScope (allowed clear)
open WhirHonestWireKeys (Outside Clean)
open WhirHonestWireTrees (Good)
open WhirMultiProof (node)
open WhirMerkleCache (keys keyOf)

variable {X : Type} (keep : Input → Prop) (ref : World)

def freeze : Program X → Program X
  | .pure a => .pure a
  | .start _ t => freeze t
  | .read x off n next =>
    if keep x then .read x off n fun y => freeze (next y)
    else freeze (next (bytes (shared ref) x off n))
  | .hash x next =>
    if keep x then .hash x fun y => freeze (next y)
    else freeze (next (sha512 (shared ref) x))

def retained : Observation → Bool
  | .start _ => false
  | .output x _ _ | .hash x _ => decide (keep x)

private theorem stream (w : World) (x : Input) (off n : ℕ) :
    bytes (shared (mix keep ref w)) x off n =
      if keep x then bytes (shared w) x off n else bytes (shared ref) x off n := by
  by_cases h : keep x <;> simp only [h,↓reduceIte,bytes] <;>
    apply congrArg List.ofFn <;> funext j <;> simp [block,shake,shared,mix,name,h]

private theorem digest (w : World) (x : Input) :
    sha512 (shared (mix keep ref w)) x =
      if keep x then sha512 (shared w) x else sha512 (shared ref) x := by
  funext j
  by_cases h : keep x <;> simp [sha512,block,shake,shared,mix,name,h]

theorem replay (p : Program X) (w : World) :
    (run (freeze keep ref p) (shared w)).run =
      (value p (mix keep ref w),(path p (mix keep ref w)).filter (retained keep)) := by
  unfold value path
  induction p with
  | pure a => rfl
  | start x t ih =>
    rw [freeze,run,ObservationReplay.run_bind,ih]
    rfl
  | read x off n next ih =>
    rw [freeze,run,ObservationReplay.run_bind]
    change _ = ((run (next (bytes (shared (mix keep ref w)) x off n)) _).run.1,
      (Observation.output x off (bytes (shared (mix keep ref w)) x off n) ::
       (run (next (bytes (shared (mix keep ref w)) x off n)) (shared (mix keep ref w))).run.2).filter _)
    rw [stream]
    split <;> rename_i h
    · rw [run,ObservationReplay.run_bind]
      simp only [List.filter_cons,retained,decide_eq_true_eq,ite_eq_left h]
      exact congrArg (fun z => (z.1,[Observation.output x off (bytes (shared w) x off n)] ++ z.2))
        (ih (bytes (shared w) x off n))
    · simpa only [List.filter_cons,retained,decide_eq_true_eq,ite_eq_right h] using
        ih (bytes (shared ref) x off n)
  | hash x next ih =>
    rw [freeze,run,ObservationReplay.run_bind]
    change _ = ((run (next (sha512 (shared (mix keep ref w)) x)) _).run.1,
      (Observation.hash x (List.ofFn (sha512 (shared (mix keep ref w)) x)) ::
       (run (next (sha512 (shared (mix keep ref w)) x)) (shared (mix keep ref w))).run.2).filter _)
    rw [digest]
    split <;> rename_i h
    · rw [run,ObservationReplay.run_bind]
      simp only [List.filter_cons,retained,decide_eq_true_eq,ite_eq_left h]
      exact congrArg (fun z => (z.1,[Observation.hash x (List.ofFn (sha512 (shared w) x))] ++ z.2))
        (ih (sha512 (shared w) x))
    · simpa only [List.filter_cons,retained,decide_eq_true_eq,ite_eq_right h] using
        ih (sha512 (shared ref) x)

def eligible (l : Trace) :=
  let log := l.filter (retained keep)
  log.length ≤ 2^42 ∧
    (∀ o ∈ log, WhirHonestNonceScope.cleanFor allowed o) ∧ ∀ w, Clean w log

theorem permitted (p : Program X) (w : World) (ok : eligible keep (path p (mix keep ref w))) :
    WhirHonestStreamEightyGame.permitted (freeze keep ref p) w := by
  unfold WhirHonestStreamEightyGame.permitted clear Good cost path
  rw [replay]
  exact ⟨ok.2.1,ok.2.2 w,ok.1⟩

def ordinary (x : Input) := allowed x ∧ Outside x ∧ ∀ l j pair, x ≠ node l j pair

theorem automatic (l : Trace) (le : (l.filter (retained ordinary)).length ≤ 2^42) :
    eligible ordinary l := by
  refine ⟨le,?_,?_⟩
  · intro o h
    have ok := (List.mem_filter.mp h).2
    cases o with
    | start => trivial
    | output | hash => exact (of_decide_eq_true ok : ordinary _).1
  · intro w x h
    obtain ⟨o,mem,eq⟩ := List.mem_filterMap.mp h
    have ok := (List.mem_filter.mp mem).2
    have pass : ordinary x := by
      cases o with
      | start => cases eq
      | output | hash =>
        simp only [keyOf] at eq
        split at eq
        · cases Option.some.inj eq
          exact of_decide_eq_true ok
        · cases eq
    exact ⟨pass.2.1,fun l j pair e => (pass.2.2 l j pair e).elim⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamSplitProgram
