module
public import FormalProof4FHE.HasteBoots.WhirDiscountMiner

@[expose] public section
/-! Both completion passes query only keys already present in the
machine history. Count distinct inputs instead of replay observations. -/
namespace FormalProof4FHE.HasteBoots.WhirVerifierKeys
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirLogSelection (Trace Case)
open WhirPreludeCases (logs tape)
open WhirSharedMachine (shared history view)
open WhirMerkleCache (keys keyOf)
open WhirDigestFinish (entry missing)
open WhirDigestClosure (extra complete)
open OracleProgram (run)
open scoped Classical
noncomputable section

theorem mapped (r : Trace) : keys (r.map view) = keys r := by
  induction r with
  | nil => rfl
  | cons x r ih =>
    unfold keys at *
    cases x <;> simp [List.filterMap_cons,view,keyOf,ih]

theorem append (r t : Trace) : keys (r ++ t) = keys r ++ keys t :=
  List.filterMap_append

theorem fetch (w : World) (xs : List Input) : keys (xs.map (entry w)) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold keys at *
    simp [entry,keyOf,bytes_length,ih]

variable {S R A : Type} (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)
    (p : OracleProgram.Program (Option A))

theorem same (observed : ∀ w, (run p (shared w)).run.2.map view =
    WhirScopedReplay.finished step start q w) (w : World) :
    (keys (run (complete step start q p) (shared w)).run.2).toFinset =
      (keys (history step q start w).2).toFinset := by
  have h := congrArg keys (observed w)
  rw [WhirScopedReplay.finished,mapped,mapped,append,fetch] at h
  rw [WhirDigestClosure.exact_run step start q p observed w]
  dsimp only
  rw [append,fetch,h]
  ext x
  simp only [List.mem_toFinset,List.mem_append]
  constructor
  · rintro ((m|m)|m)
    · exact m
    · exact List.mem_dedup.mp (List.mem_filter.mp m).1
    · split at m
      · exact List.mem_dedup.mp (List.mem_filter.mp m).1
      · contradiction
  · exact fun m => Or.inl (Or.inl m)

theorem distinct (c : Case) (r : Trace) (hr : r ∈ logs (c.withMode true).verifier) :
    (keys r).toFinset.card ≤ c.budget := by
  let _ := c.nz
  have eq := (Finset.mem_filter.mp hr).2.1
  rw [← eq]
  change (keys (run (WhirJointWitness.verifier c.l c.z c.pow18 c.d c.budget c.fuel
    c.attempts c.mode c.reg c.ctx c.left c.right c.x c.y c.lc c.rc) (shared (tape r))).run.2).toFinset.card ≤ _
  unfold WhirJointWitness.verifier
  split
  · have h := WhirScopedReplay.observations_eq c.l c.z c.pow18 c.d c.budget c.fuel
      c.attempts c.mode c.reg c.ctx c.left c.right c.x c.y c.lc c.rc
    unfold WhirScopedReplay.observations at h
    rw [same _ _ _ _ h]
    exact (List.toFinset_card_le _).trans ((List.length_filterMap_le _ _).trans
      (OracleMachineExposure.log_length_le _ _ _ _))
  · exact Nat.zero_le _

end
end FormalProof4FHE.HasteBoots.WhirVerifierKeys
