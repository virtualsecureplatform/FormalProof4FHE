module
public import FormalProof4FHE.HasteBoots.HayateSetupDriver
public import FormalProof4FHE.HasteBoots.WhirHonestRootProgram

@[expose] public section
/-!
# Bounded hash programs on the same byte oracle

A preprocessing program can choose later inputs using earlier
digests. Only ordinary hash requests are allowed. The trace keeps
multiplicities for work accounting and forgets none of the reads.
-/
namespace FormalProof4FHE.HasteBoots.HayateHashProgram

open InputIndexedOracle (World Input)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open OracleProgram (Program)
open WhirSharedMachine (shared)
open HayateDigestLog (Test)
open WhirHonestRootProgram (hash)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 20000

variable {A B : Type} (w : World) (p : Program A) (k : A → Program B)

def value := (OracleProgram.run p (shared w)).run.1
def trace := (OracleProgram.run p (shared w)).run.2

theorem bind_value :
    value w (OracleProgram.bind p k) = value w (k (value w p)) := by
  simp only [value,OracleProgram.run_bind,ObservationReplay.run_bind]

theorem bind_trace :
    trace w (OracleProgram.bind p k) = trace w p ++ trace w (k (value w p)) := by
  simp only [value,trace,OracleProgram.run_bind,ObservationReplay.run_bind]

variable (x : Input) (f : Digest → Program A)

theorem hash_value : value w (hash x) = HayateOracleSetup.hash w x := rfl

theorem step :
    trace w (.hash x f) =
      .hash x (List.ofFn (HayateOracleSetup.hash w x)) ::
        trace w (f (HayateOracleSetup.hash w x)) := by
  simp only [trace,OracleProgram.run,ObservationReplay.run_bind]
  rfl

theorem answer : value w (.hash x f) = value w (f (HayateOracleSetup.hash w x)) := by
  simp only [value,OracleProgram.run,ObservationReplay.run_bind]
  rfl

def permitted (m : ℕ) : Observation → Prop
  | .hash y _ => y.length ≤ m ∧ ¬ HayateDomains.challenge y
  | _ => False

def recorded (test : Test) : Observation → Prop
  | .hash y _ => test y (HayateOracleSetup.hash w y)
  | _ => False

def Fits (m : ℕ) := ∀ e ∈ trace w p, permitted m e
def Loaded (test : Test) := ∀ e ∈ trace w p, recorded w test e

variable (m : ℕ) (test : Test)

theorem bind_fit : Fits w (OracleProgram.bind p k) m ↔
    Fits w p m ∧ Fits w (k (value w p)) m := by
  rw [Fits,bind_trace,List.forall_mem_append]
  rfl

theorem bind_loaded : Loaded w (OracleProgram.bind p k) test ↔
    Loaded w p test ∧ Loaded w (k (value w p)) test := by
  rw [Loaded,bind_trace,List.forall_mem_append]
  rfl

theorem fit_hash : Fits w (hash x) m ↔ x.length ≤ m ∧ ¬ HayateDomains.challenge x := by
  rw [Fits,WhirHonestRootProgram.hash,step,List.forall_mem_cons]
  refine and_iff_left ?_
  intro e mem
  exact (List.not_mem_nil mem).elim

theorem loaded_hash : Loaded w (hash x) test ↔ test x (HayateOracleSetup.hash w x) := by
  rw [Loaded,WhirHonestRootProgram.hash,step,List.forall_mem_cons]
  refine and_iff_left ?_
  intro e mem
  exact (List.not_mem_nil mem).elim

end
end FormalProof4FHE.HasteBoots.HayateHashProgram
