module
public import FormalProof4FHE.HasteBoots.CheckpointRecordScope
@[expose] public section

/-! Checkpoint recording is ghost instrumentation. Erasing callback-owned
annotations preserves every private/hash query and its adaptive continuation.
Trusted verifier records are installed outside these callbacks. -/
namespace FormalProof4FHE.HasteBoots.CheckpointRecordErasure
open OracleSpec OracleComp CheckpointRecordScope
noncomputable section
variable {Cfg Input Digest A B : Type} {ι : Type} {base : OracleSpec ι}

def query : QueryImpl (CheckpointExecution.Spec base Cfg Input Digest)
    (OracleComp (CheckpointExecution.Spec base Cfg Input Digest)) where
  toFun
    | .inl request => liftM ((CheckpointExecution.Spec base Cfg Input Digest).query (.inl request))
    | .inr (.inl request) => liftM ((CheckpointExecution.Spec base Cfg Input Digest).query (.inr (.inl request)))
    | .inr (.inr _) => pure ()

def erase (program : OracleComp (CheckpointExecution.Spec base Cfg Input Digest) A) :=
  simulateQ query program

theorem erase_pure (value : A) :
    erase (pure value : OracleComp (CheckpointExecution.Spec base Cfg Input Digest) A) = pure value := rfl

theorem erase_bind (first : OracleComp (CheckpointExecution.Spec base Cfg Input Digest) A)
    (next : A → OracleComp (CheckpointExecution.Spec base Cfg Input Digest) B) :
    erase (first >>= next) = erase first >>= fun value => erase (next value) :=
  simulateQ_bind query first next

theorem erase_map (f : A → B) (program : OracleComp (CheckpointExecution.Spec base Cfg Input Digest) A) :
    erase (f <$> program) = f <$> erase program := simulateQ_map query program f

theorem erase_private (request : base.Domain) :
    erase (base := base) (Cfg := Cfg) (Input := Input) (Digest := Digest) (liftM ((CheckpointExecution.Spec base Cfg Input Digest).query (.inl request))) =
      liftM ((CheckpointExecution.Spec base Cfg Input Digest).query (.inl request)) :=
  simulateQ_spec_query query (.inl request)

theorem erase_hash (request : Input) :
    erase (base := base) (Cfg := Cfg) (Input := Input) (Digest := Digest) (liftM ((CheckpointExecution.Spec base Cfg Input Digest).query (.inr (.inl request)))) =
      liftM ((CheckpointExecution.Spec base Cfg Input Digest).query (.inr (.inl request))) :=
  simulateQ_spec_query query (.inr (.inl request))

theorem erase_record (request : Cfg × Digest) :
    erase (base := base) (Cfg := Cfg) (Input := Input) (Digest := Digest) (liftM ((CheckpointExecution.Spec base Cfg Input Digest).query (.inr (.inr request)))) = pure () :=
  simulateQ_spec_query query (.inr (.inr request))

/-- No ghost recording remains, including on paths that never return. -/
theorem erase_scoped (scope : Cfg → Prop)
    (program : OracleComp (CheckpointExecution.Spec base Cfg Input Digest) A) :
    Scoped scope (erase program) := by
  induction program using OracleComp.inductionOn with
  | pure value => exact pure_scoped scope value
  | query_bind request next ih =>
    rw [erase_bind]
    rcases request with privateQuery | (hashQuery | record)
    · rw [erase_private,query_bind_scoped]
      exact ⟨True.intro,ih⟩
    · rw [erase_hash,query_bind_scoped]
      exact ⟨True.intro,ih⟩
    · rw [erase_record,pure_bind]
      exact ih ()

/-- Any operational semantics in which annotations are unit-valued no-ops
sees exactly the same adaptive computation after callback erasure. -/
theorem simulate_erase {M : Type → Type} [Monad M] [LawfulMonad M]
    (handler : QueryImpl (CheckpointExecution.Spec base Cfg Input Digest) M)
    (noRecord : ∀ request : Cfg × Digest, handler (.inr (.inr request)) = pure ())
    (program : OracleComp (CheckpointExecution.Spec base Cfg Input Digest) A) :
    simulateQ handler (erase program) = simulateQ handler program := by
  induction program using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind request next ih =>
    rw [erase_bind,simulateQ_bind,simulateQ_bind]
    rcases request with privateQuery | (hashQuery | record)
    · rw [erase_private]
      congr 1
      funext answer
      exact ih answer
    · rw [erase_hash]
      congr 1
      funext answer
      exact ih answer
    · rw [erase_record,simulateQ_pure,simulateQ_spec_query,noRecord,pure_bind,pure_bind]
      exact ih ()

theorem erase_idempotent (program : OracleComp (CheckpointExecution.Spec base Cfg Input Digest) A) :
    erase (erase program) = erase program :=
  simulate_erase query (fun _ => rfl) program

variable [DecidableEq Input] [SampleableType Digest]

/-- The canonical cached hash and all private random draws are unchanged. -/
theorem canonical_erase (impl : QueryImpl base ProbComp)
    (program : OracleComp (CheckpointExecution.Spec base Cfg Input Digest) A) :
    simulateQ (CheckpointExecution.canonical (Cfg := Cfg) impl) (erase program) =
      simulateQ (CheckpointExecution.canonical (Cfg := Cfg) impl) program :=
  simulate_erase _ (fun _ => rfl) program

end
end FormalProof4FHE.HasteBoots.CheckpointRecordErasure
