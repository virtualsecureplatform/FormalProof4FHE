module
public import FormalProof4FHE.HasteBoots.WhirLocalMachine

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirPrefixCongruence
open InputIndexedOracle NativeTranscript OracleProgram
open OracleProgramMachine (step)
open WhirSharedMachine (history first)
open WhirMerkleCache (cache cut exists_cut)
open WhirStoppedCache (before frozenCache)
open scoped Classical
noncomputable section

variable {A : Type} (p : Program A) (u : World) (q : ℕ)

def command : Observation → Request
  | .start x => .start x
  | .output x i bs => .read x i bs.length
  | .hash x _ => .hash x

/-- Even when residual syntax differs, the completed log determines
every truncated log and next command along the realized path. -/
theorem prefix_data :
    (runPrefix q p u).run.2 = (run p u).run.2.take q ∧
    CausalSeedExposure.request step (runPrefix q p u).run.1 =
      ((run p u).run.2[q]?).map command ∧
    ∀ a, (runPrefix q p u).run.1 = .inr a ↔
      (run p u).run.2.length ≤ q ∧ (run p u).run.1 = a := by
  induction q generalizing p with
  | zero =>
    cases p <;>
      simp only [runPrefix,run,ObservationReplay.run_bind,ObservationReplay.start,ObservationReplay.read,
        ObservationReplay.hash,CanonicalTranscriptSampler.run_pure,WriterT.run_mk] <;>
      simp [CausalSeedExposure.request,step,command,bytes]
  | succ q ih =>
    cases p with
    | pure a =>
      simp only [runPrefix,run,CanonicalTranscriptSampler.run_pure]
      simp [CausalSeedExposure.request]
    | start x tail =>
      simp only [runPrefix,run,ObservationReplay.run_bind,ObservationReplay.start,WriterT.run_mk]
      simpa using ih tail
    | read x i n f =>
      simp only [runPrefix,run,ObservationReplay.run_bind,ObservationReplay.read,WriterT.run_mk]
      simpa using ih (f (bytes u x i n))
    | hash x f =>
      simp only [runPrefix,run,ObservationReplay.run_bind,ObservationReplay.hash,WriterT.run_mk]
      simpa using ih (f (sha512 u x))

variable {p u} {r : Program A}

theorem done (a : A) :
    (history step q p u).1 = .inr a ↔
      (run p (WhirSharedMachine.shared u)).run.2.length ≤ q ∧
      (run p (WhirSharedMachine.shared u)).run.1 = a := by
  rw [history,OracleProgramMachine.take_run]
  exact (prefix_data _ _ _).2.2 a

variable (eq : (run p (WhirSharedMachine.shared u)).run.2 =
    (run r (WhirSharedMachine.shared u)).run.2)
include eq

theorem logs :
    (history step q p u).2 = (history step q r u).2 := by
  simp only [history,OracleProgramMachine.take_run,(prefix_data _ _ _).1,eq]

theorem first_same :
    first step (history step q p u) = first step (history step q r u) := by
  unfold first
  rw [logs q eq]
  simp only [history,OracleProgramMachine.take_run,(prefix_data _ _ _).2.1,eq]

theorem cache_same : cache step p q u = cache step r q u := by
  funext x
  unfold cache WhirSharedMachine.seen
  rw [logs q eq]

theorem cut_le (x : Input) : before step p q x u ≤ before step r q x u := by
  let stop := fun (_ : ℕ) h => first (@step A) h = some x
  let : DecidablePred (fun i => i = q ∨ stop i (history step i p u)) :=
    fun i => @instDecidableOr _ _ (instDecidableEqNat i q) (Classical.propDecidable _)
  let : DecidablePred (fun i => i = q ∨ stop i (history step i r u)) :=
    fun i => @instDecidableOr _ _ (instDecidableEqNat i q) (Classical.propDecidable _)
  have h := Nat.find_spec (exists_cut step r stop q u)
  unfold before cut
  apply Nat.find_min' (exists_cut step p stop q u)
  rcases h with h|h
  · exact Or.inl h
  right
  unfold stop at h ⊢
  rw [first_same _ eq]
  exact h

theorem frozen (x : Input) : frozenCache step p q x u = frozenCache step r q x u := by
  unfold frozenCache
  rw [le_antisymm (cut_le q eq x) (cut_le q eq.symm x),cache_same _ eq]

end
end FormalProof4FHE.HasteBoots.WhirPrefixCongruence
